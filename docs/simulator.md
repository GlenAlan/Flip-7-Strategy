# Guide to the simulator

`sim` stands for `cargo run --release --bin sim --`, and `certify` for `cargo run --release --bin certify --`. Run everything
from the root of the repository. The options of each command are described at the top of its file in `crates/cli/src`.

## Commands

Most commands take `--players N`, `--games N` (games per seat) and `--seed N`. The commands that use the strategy library
also take `--cache DIR` (default `sim-cache`), `--rebuild 1` and `--device cpu`. If there is no graphics card, they use the
processor. The command behind each number in the paper is in the [index of the results](paper/results/README.md).

| Command | What it does |
|---|---|
| **Basics** | |
| `sim run --players 4 --hit 0.3,0.5,0.7,0.9` | plays games in which each seat draws with a fixed chance |
| `sim bench` | measures the speed |
| `sim tables` | builds or loads the strategy library for one number of players |
| `sim compare` | every strategy against round-optimal players; `--only-smart N` runs only the slow rows from the Nth |
| `sim-gui` (its own program) | a window to play a seat, with each choice compared with the card, or to watch; any strategy can take any seat, and the Simulate tab plays many games |
| **One round, solved exactly** | |
| `sim solve`, `sim analyze` | the optimal score, and simple rules compared with it |
| `sim discard` | the effect of discarding a cancelled duplicate |
| `sim solo` | a player alone, fewest rounds to 200 |
| `sim duel --rule optimal` | two players with number cards; a rule (`proven`, `card2`, `card3`) against its best reply |
| `certify solo`, `certify duel` | bounds on those values by interval arithmetic |
| `sim hazards` | how often other players stop you or make you draw |
| **The rules on the card** | |
| `sim paper` | the heuristic built up rule by rule, and with one rule removed |
| `sim levels` | the three rule sets: `--part eval`, `design`, `tweaks`, `targets`, `chart`, `match`, `bold`, `printed` and others |
| `sim search` | tunes rules, and iterates best replies |
| `sim cards`, `sim robust` | the rules with other numbers of players, and at many kinds of table |
| `sim counting` | what counting cards is worth |
| `sim others` | 29 published strategies against ours |
| **The benchmark player** | |
| `sim gap` | which kinds of decision separate the rules from the benchmark player |
| `sim distil`, `sim trees` | records its decisions, and plays the decision trees that `tools/distil.py` fits to them |
| `sim whatif`, `sim audit` | prices decisions by playing the rest of the game many times |
| `sim endgame`, `sim selfplay` | exact search of the last round, and tables from self-play |
| `sim exploit`, `sim mix`, `sim bound` | best replies to the rules, a stable mix of strategies, and an upper bound |
| **The game** | |
| `sim questions` | luck, seats, the length of a game and comebacks |
| `sim variants` | six other readings of the rulebook |
| `sim trace` | records games in full, for the check in [tools/reference](../tools/reference/RULES-AUDIT.md) |

The races are separate programs: `cargo run --release -p races --bin` followed by `race`, `nash`, `pure`, `shares` or `short94`.
`tools/race` calculates the same win shares in Python.

`sim duel` saves its progress every ten diagonals in `sim-cache/duel` and continues from there (`--fresh 1` starts again).

## Speed

With four players who draw at random, on a Ryzen 9 7950X and an RTX 5080:

| | Games per second |
|---|---|
| processor, 1 thread | 0.33 million |
| processor, 32 threads | 6.5 million |
| graphics card | 50 million |

The exact solution of a round takes 17 ms, and one decision from a hand in play takes microseconds.

## Strategies

There are two ways to write a strategy.

- The trait `Strategy` (`crates/engine/src/strategy.rs`) takes any Rust code and runs on the processor. It decides whether to draw
  and chooses targets, and it sees the whole public state.
- The enum `StrategySpec` holds the strategies that the graphics card also knows. To add one, add a variant, give it a `kind` in
  `gpu_words`, and write the same logic in `strategy_hit` and `strategy_target` in `crates/gpu/src/sim.wgsl`. A test compares the two.

| Name in the programs | In the paper |
|---|---|
| `Table`, Optimal table | the round-optimal policy |
| `Param` | thresholds, rules for the end of the game and targets, all adjustable; the simple rules and the heuristic |
| `WinTable`, Win-aware tables | tables that maximise the chance of winning |
| `Count` | thresholds on the chance of a duplicate |
| Smart | the benchmark player, or a step towards it: solves each decision for the cards that are left |
| `published.rs` | the strategies of other authors, programmed from their descriptions |

## How it is kept correct

- The deck is stored as a count of each kind of card, and a draw picks one at random from the counts. This is the same as drawing
  from a shuffled deck, and the whole state fits into the registers of a graphics card.
- The shader follows the Rust engine call for call, random numbers included. A test plays the same games on both and requires
  equal results for 1 to 36 players.
- Each rule has a test with a prepared deck (`crates/engine/src/tests.rs`).
- A second implementation, written from the rulebook alone, replayed 70,000 recorded games
  ([RULES-AUDIT.md](../tools/reference/RULES-AUDIT.md)).

## Where the rulebook is silent

- Seat 0 deals first. The player who reveals an action card plays it. Action cards from a Flip Three are played afterwards by the
  player who drew the three cards, unless that player is out.
- A player who is frozen before receiving a first card gets none in that round.
- More than 18 players use two decks, and each x2 then doubles again.
- If there is no card left to draw, the round ends and the active players bank their points. A round also ends after 376 cards per
  deck, because a Second Chance and a duplicate could otherwise return for ever.
- If a player is out during a Flip Three that came up in another Flip Three, the action cards waiting from the first are dropped.
- Equal highest scores share the win. A game stops after 1000 rounds, which only extreme strategies reach.

With four or six players, none of six other readings changes a win share by more than 0.2 points
([RULES-AUDIT.md](../tools/reference/RULES-AUDIT.md)).

## Model of a round

The solver maximises the expected value of a goal over one round, from a hand and the cards that are left. The goal can be the
points or any function of them, such as the chance of winning from the new total. It can also allow for other players who stop you
or make you draw three cards. Three things are simplified: the action cards you draw have no effect on you, a cancelled duplicate
goes back into the deck, and you hold at most one of each modifier.

## Building the documents

Run `lualatex paper` and `lualatex supplement` three times in `docs/paper`, since the two refer to each other, and
`lualatex strategy-card` in `docs`. The fonts are TeX Gyre Termes and JuliaMono, both in TeX Live. The layout is in `style.tex`, the
text in `paper-body.tex`, `supplement-body.tex` and `supp/`.
