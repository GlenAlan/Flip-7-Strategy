//! Run many games in parallel on the GPU. One shader invocation plays whole games;
//! the kernel (`sim.wgsl`) mirrors `sim-engine` exactly, so results match a CPU run
//! with the same seed bit for bit.

use std::collections::HashMap;
use std::sync::{Arc, Mutex};
use std::time::{Duration, Instant};

use sim_engine::cards::NUM_TYPES;
use sim_engine::game::{MAX_PLAYERS, MAX_STACK};
use sim_engine::strategy::{SELF_FLIP_BELOW, TABLE_WORDS};
use sim_engine::{Config, SeatStats, Stats, StrategySpec};
use wgpu::util::DeviceExt;

const WORKGROUP: u32 = 64;
const SEAT_STATS: usize = 5;
const NSTATS: usize = 3 + MAX_PLAYERS * SEAT_STATS;
/// Aim for this much GPU time per dispatch: long enough to amortise overhead, far
/// below the ~2 s Windows watchdog (TDR) limit.
const TARGET_DISPATCH: Duration = Duration::from_millis(150);

#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
struct Params {
    players: u32,
    decks: u32,
    goal: u32,
    max_rounds: u32,
    seed: u32,
    base_lo: u32,
    base_hi: u32,
    games: u32,
    per_thread: u32,
    threads: u32,
    _pad: [u32; 2],
}

/// `self_flip_below(level, k)`: the engine's `SELF_FLIP_BELOW` table as WGSL, so the
/// CPU and GPU share one definition.
fn self_flip_wgsl() -> String {
    let mut f = String::from("fn self_flip_below(level: u32, k: u32) -> u32 {\n    switch level {\n");
    for (l, row) in SELF_FLIP_BELOW.iter().enumerate() {
        let r = row.map(|b| b as u32);
        let lo = r[0] | r[1] << 8 | r[2] << 16 | r[3] << 24;
        let hi = r[4] | r[5] << 8 | r[6] << 16;
        f += &format!("        case {l}u: {{ return (select({hi}u, {lo}u, k < 4u) >> (8u * (k & 3u))) & 0xffu; }}\n");
    }
    f + "        default: { return 0u; }\n    }\n}\n"
}

pub struct GpuSim {
    device: wgpu::Device,
    queue: wgpu::Queue,
    /// One kernel per player count: private arrays sized to the real table are far
    /// cheaper than arrays sized for the maximum.
    pipelines: Mutex<HashMap<u8, wgpu::ComputePipeline>>,
    info: wgpu::AdapterInfo,
    /// Invocations launched per dispatch.
    threads: u32,
    /// Last uploaded strategy tables. Holding the specs keeps their tables alive, so
    /// comparing table addresses is enough to know the upload is still valid.
    tables: Mutex<Option<TableUpload>>,
}

struct TableUpload {
    specs: Vec<StrategySpec>,
    buffer: Arc<wgpu::Buffer>,
    offsets: Vec<u32>,
}

/// Address and length of each spec's table data, for cache comparison.
fn table_ids(strats: &[StrategySpec]) -> Vec<(usize, usize)> {
    strats.iter().map(|s| s.table_data().map_or((0, 0), |d| (d.as_ptr() as usize, d.len()))).collect()
}

impl GpuSim {
    /// Open the high-performance adapter. Kernels compile on first use per player count.
    pub fn new() -> Result<Self, String> {
        pollster::block_on(Self::new_async())
    }

    async fn new_async() -> Result<Self, String> {
        let instance = wgpu::Instance::new(wgpu::InstanceDescriptor::new_without_display_handle_from_env());
        let adapter = instance
            .request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                ..Default::default()
            })
            .await
            .map_err(|e| format!("no GPU adapter: {e}"))?;
        let info = adapter.get_info();
        let (device, queue) = adapter
            .request_device(&wgpu::DeviceDescriptor { label: Some("sim"), ..Default::default() })
            .await
            .map_err(|e| format!("cannot open GPU device: {e}"))?;

        // Enough invocations to fill a large GPU several times over.
        let threads = 1024 * 1024;
        Ok(GpuSim { device, queue, pipelines: Mutex::new(HashMap::new()), info, threads, tables: Mutex::new(None) })
    }

    fn pipeline(&self, players: u8) -> wgpu::ComputePipeline {
        let mut cache = self.pipelines.lock().expect("pipeline cache poisoned");
        cache
            .entry(players)
            .or_insert_with(|| {
                let source = format!(
                    "const MAXP: u32 = {players}u;\nconst NT: u32 = {NUM_TYPES}u;\nconst MAX_STACK: u32 = {MAX_STACK}u;\nconst WG: u32 = {WORKGROUP}u;\nconst TABLE_WORDS: u32 = {TABLE_WORDS}u;\n{}{}",
                    self_flip_wgsl(),
                    include_str!("sim.wgsl")
                );
                let module = self.device.create_shader_module(wgpu::ShaderModuleDescriptor {
                    label: Some("sim.wgsl"),
                    source: wgpu::ShaderSource::Wgsl(source.into()),
                });
                self.device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                    label: Some("sim"),
                    layout: None,
                    module: &module,
                    entry_point: Some("main"),
                    compilation_options: Default::default(),
                    cache: None,
                })
            })
            .clone()
    }

    /// Upload the strategies' tables (each distinct table once), reusing the previous
    /// upload when the same tables are passed again. Returns the buffer and each seat's
    /// word offset.
    fn upload_tables(&self, strats: &[StrategySpec]) -> (Arc<wgpu::Buffer>, Vec<u32>) {
        let mut cache = self.tables.lock().expect("table cache poisoned");
        let ids = table_ids(strats);
        if let Some(up) = cache.as_ref()
            && table_ids(&up.specs) == ids
        {
            return (up.buffer.clone(), up.offsets.clone());
        }
        let mut data: Vec<u32> = Vec::new();
        let mut seen: HashMap<(usize, usize), u32> = HashMap::new();
        let mut offsets = Vec::with_capacity(strats.len());
        for (s, id) in strats.iter().zip(&ids) {
            let off = match s.table_data() {
                None => 0,
                Some(d) => *seen.entry(*id).or_insert_with(|| {
                    let off = data.len() as u32;
                    data.extend_from_slice(d);
                    off
                }),
            };
            offsets.push(off);
        }
        if data.is_empty() {
            data.push(0); // bindings may not be empty
        }
        let buffer = Arc::new(self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
            label: Some("strategy tables"),
            contents: bytemuck::cast_slice(&data),
            usage: wgpu::BufferUsages::STORAGE,
        }));
        *cache = Some(TableUpload { specs: strats.to_vec(), buffer: buffer.clone(), offsets: offsets.clone() });
        (buffer, offsets)
    }

    pub fn adapter_name(&self) -> String {
        format!("{} ({:?})", self.info.name, self.info.backend)
    }

    /// Simulate games `first .. first + games` of run `seed`. Same results as
    /// `sim_engine::run_parallel` with the same arguments.
    pub fn run(&self, cfg: Config, strats: &[StrategySpec], seed: u32, first: u64, games: u64) -> Stats {
        assert!(strats.len() >= cfg.n(), "need one strategy per seat");
        assert_eq!(cfg.rules, 0, "the GPU kernel implements the standard reading of the rules only");
        let strats = &strats[..cfg.n()];
        let pipeline = self.pipeline(cfg.players);
        let (table_buf, offsets) = self.upload_tables(strats);
        let mut words = [[0u32; 4]; MAX_PLAYERS];
        for ((w, s), off) in words.iter_mut().zip(strats).zip(offsets) {
            *w = s.gpu_words(off);
        }
        let strat_buf = self.device.create_buffer_init(&wgpu::util::BufferInitDescriptor {
            label: Some("strategies"),
            contents: bytemuck::cast_slice(&words),
            usage: wgpu::BufferUsages::STORAGE,
        });
        let params_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("params"),
            size: std::mem::size_of::<Params>() as u64,
            usage: wgpu::BufferUsages::UNIFORM | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let stats_size = (NSTATS * 4) as u64;
        let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("stats"),
            size: stats_size,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let read_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("readback"),
            size: stats_size,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("sim"),
            layout: &pipeline.get_bind_group_layout(0),
            entries: &[
                wgpu::BindGroupEntry { binding: 0, resource: params_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 1, resource: strat_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 2, resource: out_buf.as_entire_binding() },
                wgpu::BindGroupEntry { binding: 3, resource: table_buf.as_entire_binding() },
            ],
        });

        // Per-dispatch u32 counters must not overflow: each game adds at most
        // max(max_rounds, final score) to any one counter.
        let per_game_max = cfg.max_rounds.max(cfg.target + 512) as u64;
        let max_batch = (u32::MAX as u64 / per_game_max).max(1);
        let mut batch = (self.threads as u64).min(max_batch);

        let mut total = Stats::new(cfg.n());
        let mut done = 0u64;
        while done < games {
            let len = batch.min(games - done);
            let threads = (self.threads as u64).min(len) as u32;
            let threads = threads.div_ceil(WORKGROUP) * WORKGROUP;
            let base = first + done;
            let params = Params {
                players: cfg.players as u32,
                decks: cfg.decks as u32,
                goal: cfg.target,
                max_rounds: cfg.max_rounds,
                seed,
                base_lo: base as u32,
                base_hi: (base >> 32) as u32,
                games: len as u32,
                per_thread: (len as u32).div_ceil(threads),
                threads,
                _pad: [0; 2],
            };
            self.queue.write_buffer(&params_buf, 0, bytemuck::bytes_of(&params));

            let started = Instant::now();
            let mut enc = self.device.create_command_encoder(&wgpu::CommandEncoderDescriptor { label: Some("sim") });
            enc.clear_buffer(&out_buf, 0, None);
            {
                let mut pass = enc.begin_compute_pass(&wgpu::ComputePassDescriptor { label: Some("sim"), timestamp_writes: None });
                pass.set_pipeline(&pipeline);
                pass.set_bind_group(0, &bind_group, &[]);
                pass.dispatch_workgroups(threads / WORKGROUP, 1, 1);
            }
            enc.copy_buffer_to_buffer(&out_buf, 0, &read_buf, 0, stats_size);
            self.queue.submit([enc.finish()]);

            let slice = read_buf.slice(..);
            slice.map_async(wgpu::MapMode::Read, |r| r.expect("map stats buffer"));
            self.device.poll(wgpu::PollType::wait_indefinitely()).expect("GPU poll failed");
            {
                let view = slice.get_mapped_range().expect("read stats buffer");
                let raw: &[u32] = bytemuck::cast_slice(&view);
                accumulate(&mut total, raw);
            }
            read_buf.unmap();
            let elapsed = started.elapsed();

            done += len;
            // Grow (or shrink) the next batch toward the target dispatch time.
            let scale = TARGET_DISPATCH.as_secs_f64() / elapsed.as_secs_f64().max(1e-4);
            let next = (len as f64 * scale.clamp(0.25, 4.0)) as u64;
            batch = next.clamp(WORKGROUP as u64, max_batch);
        }
        total
    }
}

fn accumulate(total: &mut Stats, raw: &[u32]) {
    total.games += raw[0] as u64;
    total.rounds += raw[1] as u64;
    total.capped += raw[2] as u64;
    for (i, s) in total.seats.iter_mut().enumerate() {
        let b = 3 + i * SEAT_STATS;
        let add = SeatStats {
            wins: raw[b] as u64,
            ties: raw[b + 1] as u64,
            points: raw[b + 2] as u64,
            busts: raw[b + 3] as u64,
            sevens: raw[b + 4] as u64,
        };
        s.wins += add.wins;
        s.ties += add.ties;
        s.points += add.points;
        s.busts += add.busts;
        s.sevens += add.sevens;
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use sim_engine::run_parallel;
    use std::sync::MutexGuard;

    /// One test uses the GPU at a time: if two devices compile shaders at once, the driver
    /// sometimes takes many minutes.
    static TURN: Mutex<()> = Mutex::new(());

    fn gpu() -> Option<(GpuSim, MutexGuard<'static, ()>)> {
        let turn = TURN.lock().unwrap_or_else(|e| e.into_inner());
        match GpuSim::new() {
            Ok(g) => Some((g, turn)),
            Err(e) => {
                eprintln!("skipping GPU test: {e}");
                None
            }
        }
    }

    /// The GPU kernel must reproduce the CPU engine exactly.
    #[test]
    fn gpu_matches_cpu_exactly() {
        let Some((gpu, _turn)) = gpu() else { return };
        let cases: Vec<(usize, Vec<f32>)> = vec![
            (1, vec![0.6]),
            (2, vec![0.3, 0.9]),
            (3, vec![0.5; 3]),
            (6, vec![0.0, 0.2, 0.4, 0.6, 0.8, 1.0]),
            (18, vec![0.55; 18]),
            (19, vec![0.7; 19]),
            (36, (0..36).map(|i| i as f32 / 36.0).collect()),
        ];
        for (players, chances) in cases {
            let cfg = Config::new(players);
            let strats: Vec<_> = chances.iter().map(|&p| StrategySpec::Random { hit_chance: p }).collect();
            let games = 20_000;
            let cpu = run_parallel(cfg, &strats, 1234, 5_000_000_000, games, 0);
            let gpu = gpu.run(cfg, &strats, 1234, 5_000_000_000, games);
            assert_eq!(cpu, gpu, "mismatch with {players} players");
        }
    }

    fn mix(mut x: u32) -> u32 {
        x ^= x >> 16;
        x = x.wrapping_mul(0x7feb352d);
        x ^= x >> 15;
        x = x.wrapping_mul(0x846ca68b);
        x ^ (x >> 16)
    }

    /// A plausible but irregular hit table: stay somewhere between 18 and 31 points.
    fn noisy_hit(key: u32, salt: u32) -> bool {
        let nums = key & 0x1fff;
        let sum: u32 = (0..13).filter(|n| nums >> n & 1 == 1).sum();
        key >> 19 == 1 || sum < 18 + mix(key ^ salt) % 14
    }

    /// Every GPU strategy kind and target rule must also match the CPU exactly.
    #[test]
    fn gpu_matches_cpu_for_every_strategy_kind() {
        use sim_engine::strategy::{COUNT_K, COUNT_S, TABLE_KEYS};
        use sim_engine::{CountThresholds, DecisionTable, ParamStrategy, TargetRule, Targeting, WinTables};
        let Some((gpu, _turn)) = gpu() else { return };

        let table = Arc::new(DecisionTable::from_fn(|k| noisy_hit(k, 1)));
        let (na, nb) = (3u32, 4u32);
        let mut bits = Vec::with_capacity((na * nb) as usize * TABLE_WORDS);
        for ctx in 0..na * nb {
            bits.extend(DecisionTable::from_fn(|k| noisy_hit(k, 100 + ctx)).bits);
        }
        assert_eq!(bits.len(), (na * nb) as usize * TABLE_KEYS / 32);
        let win = Arc::new(WinTables { bucket: 70, na, nb, bits });
        let theta = (0..COUNT_K * COUNT_S).map(|i| 6000 + mix(i as u32) % 20000).collect();
        let count = Arc::new(CountThresholds { theta });

        let rules = TargetRule::ALL;
        let targeting = |i: usize| Targeting {
            freeze: rules[i % rules.len()],
            flip_three: rules[(i + 2) % rules.len()],
            gift: rules[(i + 4) % rules.len()],
            self_flip: (i % 8) as u8,
        };
        let spec = |i: usize| -> StrategySpec {
            let t = targeting(i);
            match i % 6 {
                0 => StrategySpec::Table { table: table.clone(), targeting: t },
                1 => StrategySpec::WinTable { tables: win.clone(), targeting: t },
                2 => StrategySpec::Count { thresholds: count.clone(), targeting: t },
                3 => StrategySpec::Param(ParamStrategy { targeting: t, ..ParamStrategy::default() }),
                4 => StrategySpec::Param(ParamStrategy {
                    stay_at: [12, 20, 23, 30, 33, 40],
                    sc_hit: i.is_multiple_of(4),
                    endgame: !i.is_multiple_of(3),
                    chase: !i.is_multiple_of(5),
                    lead: [0u8, 10, 25, 3][i % 4],
                    adapt: [3i8, -2, 7, 0, -6][i % 5],
                    push: [0u8, 20, 12, 35][i % 4],
                    targeting: t,
                }),
                _ => StrategySpec::Random { hit_chance: 0.6 },
            }
        };
        for players in [1usize, 2, 3, 4, 6, 7, 12, 19, 36] {
            let cfg = Config::new(players);
            for shift in 0..if players < 6 { 6 } else { 1 } {
                let strats: Vec<_> = (0..players).map(|i| spec(i + shift)).collect();
                let games = 10_000;
                let cpu = run_parallel(cfg, &strats, 77, 3_000_000_000, games, 0);
                let gpu = gpu.run(cfg, &strats, 77, 3_000_000_000, games);
                assert_eq!(cpu, gpu, "mismatch with {players} players, shift {shift}");
            }
        }
    }
}
