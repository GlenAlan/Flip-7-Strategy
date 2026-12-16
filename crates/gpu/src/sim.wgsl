// GPU port of crates/engine/src/game.rs. One invocation plays whole games.
//
// This file mirrors the Rust engine call for call, including the order of every RNG
// draw, so a GPU run reproduces a CPU run exactly (see the parity test in lib.rs).
// The host prepends: MAXP (players in this game), NT (card types), MAX_STACK, WG
// (workgroup size), TABLE_WORDS (words per decision table). State is bit-packed to stay in registers.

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
    _pad0: u32,
    _pad1: u32,
}

@group(0) @binding(0) var<uniform> params: Params;
// Per seat: x = strategy kind, y/z/w = parameters (see StrategySpec::gpu_words).
@group(0) @binding(1) var<storage, read> strat: array<vec4<u32>>;
// [games, rounds, capped, then per seat: wins, ties, points, busts, sevens]
@group(0) @binding(2) var<storage, read_write> out_stats: array<atomic<u32>>;
// Strategy tables (decision bits, win tables, counting thresholds), at the word offsets
// given in strat[seat].y.
@group(0) @binding(3) var<storage, read> tables: array<u32>;

const NONE: u32 = 0xffffffffu;
const ROUND_DRAW_CAP_PER_DECK: u32 = 376u;  // 4 decks' worth (see game.rs)
const MAX_NUMBER: u32 = 12u;
const PLUS_FIRST: u32 = 13u;
const X2: u32 = 18u;
const FREEZE: u32 = 19u;
const FLIP_THREE: u32 = 20u;
const SECOND_CHANCE: u32 = 21u;
const CARDS_PER_DECK: u32 = 94u;

const ACTIVE: u32 = 0u;
const STAYED: u32 = 1u;
const FROZEN: u32 = 2u;
const BUSTED: u32 = 3u;

const S_GAMES: u32 = 0u;
const S_ROUNDS: u32 = 1u;
const S_CAPPED: u32 = 2u;
const S_SEAT: u32 = 3u;
const SEAT_STATS: u32 = 5u;
const S_WINS: u32 = 0u;
const S_TIES: u32 = 1u;
const S_POINTS: u32 = 2u;
const S_BUSTS: u32 = 3u;
const S_SEVENS: u32 = 4u;
const NSTATS: u32 = S_SEAT + MAXP * SEAT_STATS;

// Each invocation tallies its own games here and adds the totals to `out_stats` once
// at the end. (No workgroup memory or barriers: an earlier version reduced per
// workgroup and, rarely, lost counts with some driver compiles.)
var<private> acc: array<u32, NSTATS>;

// ---- per-invocation game state ----------------------------------------------------
// Card counts are packed four per word, one byte per type (counts never exceed 24).
const NW: u32 = (NT + 3u) / 4u;
var<private> rs: vec4<u32>;
var<private> deck: array<u32, NW>;
var<private> deck_len: u32;
var<private> pile: array<u32, NW>;      // discard pile
var<private> pile_len: u32;
var<private> tabled: array<u32, NW>;    // cards in front of players this round
var<private> tabled_len: u32;
// Player word: numbers 0-12 | status 13-14 | second chance 15 | doubles 16-17 |
// bonus 18-24 | cards in front 25-31
var<private> pl: array<u32, MAXP>;
var<private> pm: array<u32, MAXP>;     // modifiers held this round (bit = card - 13)
var<private> tot: array<u32, MAXP>;
var<private> n_active: u32;
var<private> over: bool;
var<private> round_no: u32;
var<private> round_draws: u32;   // cards drawn this round (safety cap, as on the CPU)
var<private> dealer: u32;
// Flip Three frame word: seat 0-5 | cards left 6-7 | deferred count 8-9 |
// next deferred 10-11 | deferred cards 12-26 (5 bits each)
var<private> frames: array<u32, MAX_STACK>;
var<private> sp: u32;

// ---- packed counts ------------------------------------------------------------------
fn shift_of(t: u32) -> u32 { return (t & 3u) * 8u; }
fn count_of(w: u32, t: u32) -> u32 { return (w >> shift_of(t)) & 0xffu; }
fn tab_add(t: u32) { tabled[t >> 2u] += 1u << shift_of(t); tabled_len += 1u; }
fn tab_sub(t: u32) { tabled[t >> 2u] -= 1u << shift_of(t); tabled_len -= 1u; }
fn pile_add(t: u32) { pile[t >> 2u] += 1u << shift_of(t); pile_len += 1u; }

// ---- rng: xoshiro128** (matches engine/src/rng.rs) ---------------------------------
fn mix32(x0: u32) -> u32 {
    var x = x0;
    x ^= x >> 16u;
    x *= 0x7feb352du;
    x ^= x >> 15u;
    x *= 0x846ca68bu;
    x ^= x >> 16u;
    return x;
}

fn rotl(x: u32, k: u32) -> u32 {
    return (x << k) | (x >> (32u - k));
}

fn rng_seed(lo: u32, hi: u32) {
    var x = mix32(params.seed ^ mix32(lo ^ mix32(hi ^ 0x9e3779b9u)));
    x += 0x9e3779b9u; rs.x = mix32(x);
    x += 0x9e3779b9u; rs.y = mix32(x);
    x += 0x9e3779b9u; rs.z = mix32(x);
    x += 0x9e3779b9u; rs.w = mix32(x);
    if (all(rs == vec4<u32>(0u))) {
        rs.x = 1u;
    }
}

fn next_u32() -> u32 {
    let result = rotl(rs.y * 5u, 7u) * 9u;
    let t = rs.y << 9u;
    rs.z ^= rs.x;
    rs.w ^= rs.y;
    rs.y ^= rs.z;
    rs.x ^= rs.w;
    rs.z ^= t;
    rs.w = rotl(rs.w, 11u);
    return result;
}

fn below(n: u32) -> u32 {
    return next_u32() % n;
}

// ---- player word helpers -----------------------------------------------------------
fn p_numbers(p: u32) -> u32 { return pl[p] & 0x1fffu; }
fn p_status(p: u32) -> u32 { return (pl[p] >> 13u) & 3u; }
fn p_sc(p: u32) -> bool { return ((pl[p] >> 15u) & 1u) == 1u; }
fn p_doubles(p: u32) -> u32 { return (pl[p] >> 16u) & 3u; }
fn p_bonus(p: u32) -> u32 { return (pl[p] >> 18u) & 0x7fu; }
fn p_front(p: u32) -> u32 { return pl[p] >> 25u; }
fn set_status(p: u32, s: u32) { pl[p] = (pl[p] & ~(3u << 13u)) | (s << 13u); }
fn set_sc(p: u32, v: bool) { pl[p] = (pl[p] & ~(1u << 15u)) | (select(0u, 1u, v) << 15u); }
fn front_inc(p: u32) { pl[p] += 1u << 25u; }
fn front_dec(p: u32) { pl[p] -= 1u << 25u; }

fn number_sum(nums: u32) -> u32 {
    var m = nums;
    var s = 0u;
    loop {
        if (m == 0u) { break; }
        s += firstTrailingBit(m);
        m &= m - 1u;
    }
    return s;
}

fn round_score(p: u32) -> u32 {
    if (p_status(p) == BUSTED) { return 0u; }
    let nums = p_numbers(p);
    var s = (number_sum(nums) << p_doubles(p)) + p_bonus(p);
    if (countOneBits(nums) == 7u) { s += 15u; }
    return s;
}

fn seat_stat(seat: u32, k: u32) -> u32 {
    return S_SEAT + seat * SEAT_STATS + k;
}

// ---- frame word helpers ------------------------------------------------------------
fn f_seat(f: u32) -> u32 { return f & 63u; }
fn f_left(f: u32) -> u32 { return (f >> 6u) & 3u; }
fn f_count(f: u32) -> u32 { return (f >> 8u) & 3u; }
fn f_next(f: u32) -> u32 { return (f >> 10u) & 3u; }
fn f_card(f: u32, k: u32) -> u32 { return (f >> (12u + 5u * k)) & 31u; }

// ---- strategies (match engine/src/strategy.rs) -------------------------------------
fn eligible(i: u32, seat: u32, gift: bool) -> bool {
    if (p_status(i) != ACTIVE) { return false; }
    return !gift || (i != seat && !p_sc(i));
}

fn count_candidates(seat: u32, gift: bool) -> u32 {
    var c = 0u;
    for (var i = 0u; i < MAXP; i++) {
        if (eligible(i, seat, gift)) { c += 1u; }
    }
    return c;
}

fn nth_candidate(seat: u32, gift: bool, n: u32) -> u32 {
    var k = n;
    for (var i = 0u; i < MAXP; i++) {
        if (eligible(i, seat, gift)) {
            if (k == 0u) { return i; }
            k -= 1u;
        }
    }
    return 0u;
}

fn projected(i: u32) -> u32 { return tot[i] + round_score(i); }

// Shared endgame overrides: 0 = no opinion, 1 = stay, 2 = hit.
fn endgame(seat: u32, stay_rule: bool, chase_rule: bool, lead: u32) -> u32 {
    let mine = projected(seat);
    var best_active = 0u;
    var best_done = 0u;
    for (var i = 0u; i < MAXP; i++) {
        if (i == seat) { continue; }
        let pr = projected(i);
        if (p_status(i) == ACTIVE) { best_active = max(best_active, pr); } else { best_done = max(best_done, pr); }
    }
    if (stay_rule && mine >= params.goal && mine > best_done && mine > best_active + lead) { return 1u; }
    if (chase_rule && best_done >= params.goal && best_done >= mine) { return 2u; }
    return 0u;
}

fn hand_key(seat: u32) -> u32 {
    return p_numbers(seat) | (pm[seat] << 13u) | (select(0u, 1u, p_sc(seat)) << 19u);
}

fn table_bit(off: u32, key: u32) -> bool {
    return ((tables[off + (key >> 5u)] >> (key & 31u)) & 1u) == 1u;
}

// Card counting: compare (copies of your numbers left) / (drawable cards left) in the
// pile the next card comes from with theta / 65536.
fn count_hit(seat: u32, off: u32) -> bool {
    let eg = endgame(seat, true, true, 0u);
    if (eg != 0u) { return eg == 2u; }
    if (p_sc(seat)) { return true; }
    let nums = p_numbers(seat);
    let k = countOneBits(nums);
    if (k == 0u) { return true; }
    let fz = FREEZE >> 2u;
    let f3 = FLIP_THREE >> 2u;
    let deck_drawable = deck_len - count_of(deck[fz], FREEZE) - count_of(deck[f3], FLIP_THREE);
    let use_deck = deck_drawable > 0u;
    var total = deck_drawable;
    if (!use_deck) {
        total = pile_len - count_of(pile[fz], FREEZE) - count_of(pile[f3], FLIP_THREE);
    }
    if (total == 0u) { return false; }
    var danger = 0u;
    var m = nums;
    loop {
        if (m == 0u) { break; }
        let t = firstTrailingBit(m);
        danger += count_of(select(pile[t >> 2u], deck[t >> 2u], use_deck), t);
        m &= m - 1u;
    }
    let sc = min(round_score(seat) / 2u, 63u);
    let theta = tables[off + min(k, 7u) * 64u + sc];
    return danger * 65536u < theta * total;
}

fn param_hit(seat: u32, s: vec4<u32>) -> bool {
    let flags = s.z >> 16u;
    let eg = endgame(seat, (flags & 2u) != 0u, (flags & 4u) != 0u, (s.w >> 8u) & 0xffu);
    if (eg != 0u) { return eg == 2u; }
    // Endgame rule E3 (ParamStrategy::push): within `push` of the target and not ahead.
    let push = (s.w >> 16u) & 0xffu;
    if (push != 0u) {
        let mine = projected(seat);
        if (mine + push >= params.goal) {
            for (var i = 0u; i < MAXP; i++) {
                if (i != seat && projected(i) >= mine) { return true; }
            }
        }
    }
    if ((flags & 1u) != 0u && p_sc(seat)) { return true; }
    let nums = p_numbers(seat);
    let k = countOneBits(nums);
    if (k == 0u) { return true; }
    if (k >= 7u) { return false; }
    var limit: u32;
    if (k <= 4u) {
        limit = (s.y >> (8u * (k - 1u))) & 0xffu;
    } else {
        limit = (s.z >> (8u * (k - 5u))) & 0xffu;
    }
    // Score adaptation (ParamStrategy::shift): signed byte in w.
    let adapt = (i32(s.w << 24u)) >> 24u;
    var shift = 0;
    if (adapt != 0) {
        var best_other = 0u;
        for (var i = 0u; i < MAXP; i++) {
            if (i != seat) { best_other = max(best_other, projected(i)); }
        }
        let gap = clamp(i32(best_other) - i32(tot[seat]), -60, 60);
        shift = adapt * gap / 20;
    }
    return i32(number_sum(nums)) < i32(limit) + shift;
}

fn win_table_hit(seat: u32, s: vec4<u32>) -> bool {
    let eg = endgame(seat, true, true, 0u);
    if (eg != 0u) { return eg == 2u; }
    var best_other = 0u;
    for (var i = 0u; i < MAXP; i++) {
        if (i != seat) { best_other = max(best_other, projected(i)); }
    }
    let bucket = s.z & 0xffu;
    let na = (s.z >> 8u) & 0xffu;
    let nb = s.z >> 16u;
    let ctx = min(tot[seat] / bucket, na - 1u) * nb + min(best_other / bucket, nb - 1u);
    return table_bit(s.y + ctx * TABLE_WORDS, hand_key(seat));
}

fn strategy_hit(seat: u32) -> bool {
    let s = strat[seat];
    switch s.x & 0xffu {
        case 0u: { return (next_u32() >> 8u) < s.y; }       // Random
        case 1u: { return table_bit(s.y, hand_key(seat)); } // Table
        case 2u: { return win_table_hit(seat, s); }         // WinTable
        case 3u: { return count_hit(seat, s.y); }           // Count
        case 4u: { return param_hit(seat, s); }             // Param
        default: { return false; }
    }
}

// Deterministic target rules (engine strategy::rule_target).
fn rule_target(seat: u32, rule: u32, gift: bool) -> u32 {
    var best = NONE;
    var best_v = 0u;
    for (var i = 0u; i < MAXP; i++) {
        if (i == seat || !eligible(i, seat, gift)) { continue; }
        var v: u32;
        switch rule {
            case 2u: { v = round_score(i); }
            case 3u: { v = 100000u - round_score(i); }
            case 4u: { v = 1000000u - projected(i); }
            case 5u: { v = tot[i]; }
            case 6u: { v = 100000u + tot[i] - round_score(i); }
            default: { v = projected(i); }
        }
        if (best == NONE || v > best_v) {
            best = i;
            best_v = v;
        }
    }
    return select(best, seat, best == NONE);
}

fn strategy_target(seat: u32, card: u32, gift: bool, count: u32) -> u32 {
    // Flip Three on yourself when cheap (Targeting::flips_self).
    if (card == FLIP_THREE && eligible(seat, seat, false)) {
        let nums = p_numbers(seat);
        let k = countOneBits(nums);
        if (k < 7u && number_sum(nums) < self_flip_below((strat[seat].x >> 17u) & 7u, k)) { return seat; }
    }
    var shift = 14u;
    if (card == FREEZE) { shift = 8u; } else if (card == FLIP_THREE) { shift = 11u; }
    let rule = (strat[seat].x >> shift) & 7u;
    if (rule == 0u) { return nth_candidate(seat, gift, below(count)); }
    return rule_target(seat, rule, gift);
}

// Forced when only one candidate; otherwise ask the strategy.
fn choose(seat: u32, card: u32, gift: bool, count: u32) -> u32 {
    if (count == 1u) { return nth_candidate(seat, gift, 0u); }
    return strategy_target(seat, card, gift, count);
}

// ---- game --------------------------------------------------------------------------
fn draw() -> u32 {
    if (round_draws >= ROUND_DRAW_CAP_PER_DECK * params.decks) { return NONE; }
    round_draws += 1u;
    if (deck_len == 0u) {
        if (pile_len == 0u) { return NONE; }
        for (var w = 0u; w < NW; w++) {
            deck[w] = pile[w];
            pile[w] = 0u;
        }
        deck_len = pile_len;
        pile_len = 0u;
    }
    var r = below(deck_len);
    for (var w = 0u; w < NW; w++) {
        let word = deck[w];
        for (var b = 0u; b < 4u; b++) {
            let c = (word >> (8u * b)) & 0xffu;
            if (r < c) {
                deck[w] = word - (1u << (8u * b));
                deck_len -= 1u;
                return w * 4u + b;
            }
            r -= c;
        }
    }
    return NONE;
}

fn apply_card(seat: u32, card: u32) {
    if (card <= MAX_NUMBER) {
        let bit = 1u << card;
        if ((pl[seat] & bit) != 0u) {
            if (p_sc(seat)) {
                set_sc(seat, false);
                front_dec(seat);
                tab_sub(SECOND_CHANCE);
                pile_add(SECOND_CHANCE);
                pile_add(card);
            } else {
                set_status(seat, BUSTED);
                n_active -= 1u;
                tab_add(card);
            }
        } else {
            pl[seat] |= bit;
            front_inc(seat);
            tab_add(card);
            if (countOneBits(p_numbers(seat)) == 7u) {
                over = true;
            }
        }
    } else if (card == SECOND_CHANCE) {
        if (!p_sc(seat)) {
            set_sc(seat, true);
            front_inc(seat);
            tab_add(card);
        } else {
            let count = count_candidates(seat, true);
            if (count == 0u) {
                pile_add(card);
            } else {
                let to = choose(seat, card, true, count);
                set_sc(to, true);
                front_inc(to);
                tab_add(card);
            }
        }
    } else {
        pm[seat] |= 1u << (card - PLUS_FIRST);
        if (card == X2) {
            pl[seat] += 1u << 16u;
        } else {
            pl[seat] += ((card - MAX_NUMBER) * 2u) << 18u;
        }
        front_inc(seat);
        tab_add(card);
    }
}

fn play_action(giver: u32, card: u32) {
    let count = count_candidates(giver, false);
    if (count == 0u) {
        pile_add(card);
        return;
    }
    let to = choose(giver, card, false, count);
    tab_add(card);
    front_inc(to);
    if (card == FREEZE) {
        set_status(to, FROZEN);
        n_active -= 1u;
    } else {
        frames[sp] = to | (3u << 6u);
        sp += 1u;
    }
}

fn run_stack() {
    loop {
        if (sp == 0u || over) { break; }
        let top = sp - 1u;
        let f = frames[top];
        let t = f_seat(f);
        if (f_left(f) > 0u && p_status(t) == ACTIVE) {
            frames[top] = f - (1u << 6u);
            let card = draw();
            if (card == NONE) {
                over = true;
                continue;
            }
            if (card == FREEZE || card == FLIP_THREE) {
                let k = f_count(f);
                frames[top] = (f - (1u << 6u) + (1u << 8u)) | (card << (12u + 5u * k));
            } else {
                apply_card(t, card);
            }
            continue;
        }
        let nd = f_count(f);
        let nx = f_next(f);
        if (p_status(t) == BUSTED || nx == nd) {
            for (var k = nx; k < nd; k++) {
                tab_add(f_card(f, k));
            }
            sp -= 1u;
            continue;
        }
        frames[top] = f + (1u << 10u);
        play_action(t, f_card(f, nx));
    }
}

fn give_card(seat: u32) {
    let card = draw();
    if (card == NONE) {
        over = true;
        return;
    }
    if (card == FREEZE || card == FLIP_THREE) {
        play_action(seat, card);
        run_stack();
    } else {
        apply_card(seat, card);
    }
}

fn play_round() {
    round_no += 1u;
    round_draws = 0u;
    over = false;
    n_active = MAXP;
    for (var i = 0u; i < MAXP; i++) { pl[i] = 0u; pm[i] = 0u; }

    for (var i = 1u; i <= MAXP; i++) {
        if (over) { break; }
        let seat = (dealer + i) % MAXP;
        if (p_status(seat) == ACTIVE) { give_card(seat); }
    }
    var seat = (dealer + 1u) % MAXP;
    loop {
        if (over || n_active == 0u) { break; }
        if (p_status(seat) == ACTIVE) {
            if (p_front(seat) == 0u || strategy_hit(seat)) {
                give_card(seat);
            } else {
                set_status(seat, STAYED);
                n_active -= 1u;
            }
        }
        seat = (seat + 1u) % MAXP;
    }

    // end of round. Busts and sevens are tallied here rather than when they happen:
    // a player busts at most once per round and only one player can reach seven, so
    // the counts are the same, and indexing the tallies by a loop counter (not a
    // runtime seat) lets the compiler keep them in registers.
    for (var i = 0u; i < MAXP; i++) {
        tot[i] += round_score(i);
        if (p_status(i) == BUSTED) { acc[seat_stat(i, S_BUSTS)] += 1u; }
        if (countOneBits(p_numbers(i)) == 7u) { acc[seat_stat(i, S_SEVENS)] += 1u; }
    }
    loop {
        if (sp == 0u) { break; }
        let f = frames[sp - 1u];
        for (var k = f_next(f); k < f_count(f); k++) {
            tab_add(f_card(f, k));
        }
        sp -= 1u;
    }
    for (var w = 0u; w < NW; w++) {
        pile[w] += tabled[w];
        tabled[w] = 0u;
    }
    pile_len += tabled_len;
    tabled_len = 0u;
}

fn copies_per_deck(t: u32) -> u32 {
    if (t == 0u) { return 1u; }
    if (t <= MAX_NUMBER) { return t; }
    if (t <= X2) { return 1u; }
    return 3u;
}

fn play_game(lo: u32, hi: u32) {
    rng_seed(lo, hi);
    for (var w = 0u; w < NW; w++) {
        deck[w] = 0u;
        pile[w] = 0u;
        tabled[w] = 0u;
    }
    for (var t = 0u; t < NT; t++) {
        deck[t >> 2u] += (copies_per_deck(t) * params.decks) << shift_of(t);
    }
    deck_len = params.decks * CARDS_PER_DECK;
    pile_len = 0u;
    tabled_len = 0u;
    for (var i = 0u; i < MAXP; i++) { tot[i] = 0u; pl[i] = 0u; pm[i] = 0u; }
    sp = 0u;
    dealer = 0u;
    round_no = 0u;

    var best = 0u;
    loop {
        play_round();
        best = 0u;
        for (var i = 0u; i < MAXP; i++) { best = max(best, tot[i]); }
        if (best >= params.goal || round_no >= params.max_rounds) { break; }
        dealer = (dealer + 1u) % MAXP;
    }

    var winners = 0u;
    for (var i = 0u; i < MAXP; i++) {
        if (tot[i] == best) { winners += 1u; }
    }
    for (var i = 0u; i < MAXP; i++) {
        acc[seat_stat(i, S_POINTS)] += tot[i];
        if (tot[i] == best) {
            acc[seat_stat(i, select(S_WINS, S_TIES, winners > 1u))] += 1u;
        }
    }
    acc[S_GAMES] += 1u;
    acc[S_ROUNDS] += round_no;
    if (best < params.goal) { acc[S_CAPPED] += 1u; }
}

@compute @workgroup_size(WG)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    for (var i = 0u; i < NSTATS; i++) { acc[i] = 0u; }
    for (var k = 0u; k < params.per_thread; k++) {
        let idx = k * params.threads + gid.x;
        if (idx < params.games) {
            let lo = params.base_lo + idx;
            let hi = params.base_hi + select(0u, 1u, lo < params.base_lo);
            play_game(lo, hi);
        }
    }
    for (var i = 0u; i < NSTATS; i++) {
        if (acc[i] != 0u) { atomicAdd(&out_stats[i], acc[i]); }
    }
}
