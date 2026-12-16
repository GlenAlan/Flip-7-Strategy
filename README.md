# Flip 7 Strategy
Flip 7 is a risk management card game designed by Eric Olsen.  
  
In Flip 7 you draw number cards and lose the score of the round if you draw a number twice. There are as many
cards of each number as its value, so the cards that are worth most are also the riskiest.

This repo analyses the the complete game and various simplifications to prove, and calculate strong strategies for maximising win probability.

| Read | |
|---|---|
| [Paper](docs/paper/paper.pdf) | proofs, findings and analysis of flip 7 |
| [Supplement](docs/paper/supplement.pdf) | other proofs, further results, etc. |
| [Strategy card](docs/strategy-card.pdf) | three sets of playable strategies |
| [Rules of the game](docs/rules.md) | rules summary |

## Main results

- With number cards only, looking one card ahead is optimal for every deck. This is proved in Lean.
- In the full round, optimal play scores 22.23 points on average. Stopping at a sum of 25, except with a Second
  Chance, gives 99.56% of that.
- The policy with the most points does not win most often. In a race to 200 points, higher thresholds score less but
  win more than an equal share if and only if there are at least four players.
- In the complete game, simple rules already win well above an equal share. The table shows how often one player wins against
  opponents who play every round for the most points.

| Win share (%) | 2 players | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|
| Equal share | 50.0 | 33.3 | 25.0 | 20.0 | 16.7 |
| Simple rules | 53.7 | 38.0 | 30.1 | 25.0 | 21.5 |
| Intermediate rules | 54.5 | 38.8 | 30.8 | 25.8 | 22.4 |
| Advanced rules, with card counting | 55.3 | 39.9 | 31.5 | 26.5 | 23.1 |

The count on the card is rounded so that it can be kept in the head. With the exact count, as in the paper, the advanced
rules win 32.1% with four players.

## Strategy

A player's *total* is the points they have banked plus the points in front of them this round. Once anyone's total
reaches 180, check rules 3 and 4 first.

1. **Free hits.** Hit while you have no number cards, and while you hold a Second Chance.
2. **When to stay.** Otherwise, stay as soon as your number cards, without modifiers, add up to at least the number in
   this table.

   | Numbers held | 1 or 2 | 3 | 4 | 5 | 6 |
   |---|---|---|---|---|---|
   | Four or more players | hit | 27 | 29 | 31 | 40 |
   | Three players | hit | 26 | 27 | 29 | 40 |
   | Two players | hit | 25 | 25 | 27 | 36 |

3. **Stay to win.** Stay if your total is 200 or more, ahead of everyone who has finished the round, and more than 20
   points ahead of everyone still in it.
4. **Don't stop behind.** Keep hitting if a player who has finished the round has 200 or more and you are not ahead of
   them, or if your total is 180 or more and someone else's is at least as high.
5. **Action cards.** Freeze the opponent with the most points banked after taking off the points in front of them. Play
   Flip Three on yourself while you hold no numbers, otherwise on the opponent with the most points in front of them.
   Give a spare Second Chance to the opponent with the lowest total.

The [strategy card](docs/strategy-card.pdf) also has the simple rules, the advanced rules and a chart for the end of the game.

## Try it

You need [Rust](https://rustup.rs) 1.95 or newer. Run everything from the root of the repository.

```sh
cargo run --release --bin sim-gui                      # play or watch games, with advice from the strategy card
cargo run --release --bin sim -- levels --part eval    # the win shares of the three rule sets
cargo test --workspace --release
```

A graphics card may make the simulations faster but is not required. The first run builds tables in seconds and
keeps them in `sim-cache/`. The other commands are in the [guide to the simulator](docs/simulator.md).

## Contents

| Folder | |
|---|---|
| `crates/engine` | the rules of the game |
| `crates/gpu` | the same rules as a compute shader |
| `crates/solver` | exact solutions of a round, of a player alone and of two players with number cards |
| `crates/strategies` | all strategies, from the rules on the card to the benchmark player |
| `crates/cli` | `sim`, the program for the simulations |
| `crates/gui` | `sim-gui`, the Flip 7 Simulator: a window to play, watch and simulate |
| `crates/certify` | proves bounds on the exact values with interval arithmetic |
| `crates/races` | races between players with independent rounds |
| `proofs` | the [Lean proofs](proofs/CardProofs/README.md), and programs in Python that check the same numbers |
| `tools` | analysis in Python, and a [second implementation of the rules](tools/reference/RULES-AUDIT.md) that checks the first |
| `docs/paper` | source of the paper and the supplement, and the [output of every run](docs/paper/results/README.md) |

## Reproducing the results

Every program has a fixed seed, so the same command gives the same numbers. The [index of the results](docs/paper/results/README.md)
lists the command, the output and the table for each run. Most take minutes on a 16-core computer with a graphics card, a few
take hours. The Lean proofs build with `lake build` in `proofs/CardProofs`, which takes about two hours on one core.

## Licence

The code, including the proofs, is under the [MIT licence](LICENSE). Everything in `docs`, which is the paper, the supplement, the
strategy card, the results and the other texts, is under [CC BY 4.0](docs/LICENSE): you may share and adapt it if you name
the author, Glen Alan Pearce, and say what you changed.

## The game

Flip 7 is published by The Op. This project is independent and not connected with the publisher.
