# Output of the runs behind the paper

Each file is the output of one command, unchanged except that progress lines and local paths were removed. Every program has
a fixed seed, so the same command gives the same numbers; `--seed` selects other deals. `sim` and `certify` stand for
`cargo run --release --bin sim --` and `cargo run --release --bin certify --`, and `race`, `nash`, `pure`, `short94` and `shares`
for `cargo run --release -p races --bin` with that name. The results of `sim` do not depend on the number of threads, and the
graphics card and the processor play the same games.

Some files are older than the final text and use earlier names:

| In the files | In the paper |
|---|---|
| Optimal table | the round-optimal policy, rho |
| Smart, best computer strategy, strongest policy | the benchmark player, pi, or a step towards it |
| The card, strategy card, Tuned rules | sigma_0: the heuristic without rule 3(c), with Freeze at the highest total |
| The card with E3 | sigma_0 with rule 3(c) |
| Simple, intermediate, advanced | the simple rules, the heuristic sigma, and the advanced rules |
| Win-aware tables | tables that maximise w |
| Model R, Model S | the full round, and the player alone |
| Fair share | the share of an equal player |

## One round

| File | Command | Used for |
|---|---|---|
| [numbers-only.txt](numbers-only.txt) | `python proofs/check_numbers_only.py` | Table I, Table S3 |
| [analyze.txt](analyze.txt) | `sim analyze` | Table II, Figure 1, Table S5, Table S9 |
| [full-round.txt](full-round.txt) | `python proofs/check_full_round.py` | the second program for the same values; stopping at 21 duplicates, Section S3 |
| [lookahead-loss.txt](lookahead-loss.txt) | `python tools/lookahead_loss.py` | Table S4 |
| [discard.txt](discard.txt) | `sim discard` | a cancelled duplicate that is discarded |
| [hazards.txt](hazards.txt) | `sim hazards --players 4` | the chance of a Freeze or Flip Three, Section S1 |
| [short94.txt](short94.txt) | `short94` | one player and all 94 cards, Section S3 |

## The race

| File | Command | Used for |
|---|---|---|
| [race-scores.txt](race-scores.txt) | `python tools/race/dist.py` | Table S6 |
| [race-shares.txt](race-shares.txt) | `python tools/race/shares.py MODEL for MODEL = full, numbers and numbers0, then python tools/race/tables.py` | Table S7, Theorem 13, Proposition 14 |
| [race-widths.txt](race-widths.txt) | `printed by python tools/race/shares.py` | the width of the intervals, Section S13 |
| [race-second-program.txt](race-second-program.txt) | `shares > FILE, then python tools/race/compare.py FILE` | the two programs for the shares, Section S13 |
| [race-why.txt](race-why.txt) | `python tools/race/why.py` | Table S8 |
| [best-reply-two-numbers.txt](best-reply-two-numbers.txt) | `race two numbers` | Table S13 |
| [best-reply-three-numbers.txt](best-reply-three-numbers.txt) | `race three numbers` | Table S13 |
| [best-reply-four-numbers.txt](best-reply-four-numbers.txt) | `race four numbers` | Table S13 |
| [best-reply-two-full.txt](best-reply-two-full.txt) | `race two full` | Table S13 |
| [best-reply-list-numbers.txt](best-reply-list-numbers.txt) | `race list numbers` | Table S13, lower bounds |
| [best-reply-list-full.txt](best-reply-list-full.txt) | `race list full 8` | Table S13, lower bounds |
| [equilibrium.txt](equilibrium.txt) | `nash numbers` | the equilibrium of two players, Section S4-C |
| [equilibrium-pure.txt](equilibrium-pure.txt) | `pure numbers` | the same without mixing, Section S4-C |

## The heuristic

| File | Command | Used for |
|---|---|---|
| [ladder.txt](ladder.txt) | `sim paper --part ladder` | Table III |
| [ladder-new-deals.txt](ladder-new-deals.txt) | `sim paper --part ladder --seed 90210` | the check on new deals |
| [ablate.txt](ablate.txt) | `sim paper --part ablate` | Figure 3, Table S15 |
| [players.txt](players.txt) | `sim paper --part players` | Table V, Table S20 |
| [players-new-deals.txt](players-new-deals.txt) | `sim paper --part players --seed 90210` | the check on new deals |
| [cards.txt](cards.txt) | `sim cards --games 2000000` | Table S20 |
| [search-players.txt](search-players.txt) | `sim search --players N, then sim compare --players N --cpu-games 0, for N = 2, 3, 5 to 8` | the last column of Table S20 |
| [search-4.txt](search-4.txt) | `sim search --players 4` | Section S6 |
| [compare-4.txt](compare-4.txt) | `sim compare --players 4 --games 4000000 --cpu-games 0` | thresholds that follow the difference in totals, Section S6 |
| [thresholds-3.txt](thresholds-3.txt) | `sim levels --part tweaks --players 3` | the thresholds for three players, Section S7 |
| [last-player.txt](last-player.txt) | `sim paper --part last` | the last active player, and the benchmark player without playing out the end in a million games |
| [variants-3.txt](variants-3.txt) | `sim variants --players 3 --games 5000000` | Section S1 |
| [variants-4.txt](variants-4.txt) | `sim variants --players 4 --games 10000000` | Table S1 |
| [variants-6.txt](variants-6.txt) | `sim variants --players 6 --games 5000000` | Section S1 |

## The benchmark player

| File | Command | Used for |
|---|---|---|
| [best-2.txt](best-2.txt) | `sim compare --players 2 --only-smart 7 --cpu-games 400000` | Table V |
| [best-3.txt](best-3.txt) | `sim compare --players 3 --only-smart 7 --cpu-games 133333` | Table V |
| [best-4.txt](best-4.txt) | `sim compare --players 4 --only-smart 7 --cpu-games 100000` | Table V, Table III |
| [best-5.txt](best-5.txt) | `sim compare --players 5 --only-smart 7 --cpu-games 80000` | Table V |
| [best-6.txt](best-6.txt) | `sim compare --players 6 --only-smart 7 --cpu-games 66666` | Table V |
| [best-7.txt](best-7.txt) | `sim compare --players 7 --only-smart 7 --cpu-games 57142` | Table V |
| [best-8.txt](best-8.txt) | `sim compare --players 8 --only-smart 7 --cpu-games 50000` | Table V |
| [best-4-new-deals.txt](best-4-new-deals.txt) | `sim compare --players 4 --only-smart 7 --cpu-games 100000 --seed 1214` | the check on new deals |
| [build-1.txt](build-1.txt) | `sim compare --players 4 --games 4000000 --cpu-games 50000` | Table S14, first four rows |
| [build-2.txt](build-2.txt) | `sim compare --players 4 --only-smart 4 --cpu-games 400000` | Table S14, next two rows |
| [build-3.txt](build-3.txt) | `sim compare --players 4 --only-smart 5 --cpu-games 100000` | Table S14, last rows; Table III, without playing out the end |
| [play-out-every-decision.txt](play-out-every-decision.txt) | `sim paper --part playout` | playing out all choices to draw or stop, Section S5 |
| [play-out-500.txt](play-out-500.txt) | `sim paper --part playout --cpu-games 25000 --rollouts 500` | the same with at most 500 games per choice |
| [modifiers.txt](modifiers.txt) | `sim paper --part modifiers` | decisions changed by the modifiers, Section S5 |
| [play-out-limits.txt](play-out-limits.txt) | `a tuning run whose program is no longer in the repository` | measuring w again with the benchmark player, Section S5 |
| [gap-3.txt](gap-3.txt) | `sim gap --players 3 --cpu-games 30000 --base final --forward 1` | Table S18 |
| [gap-4.txt](gap-4.txt) | `sim gap --players 4 --cpu-games 100000 --base final` | Table IV, Table S18 |
| [gap-6.txt](gap-6.txt) | `sim gap --players 6 --cpu-games 30000 --base final --forward 1` | Table S18 |
| [gap-8.txt](gap-8.txt) | `sim gap --players 8 --cpu-games 30000 --base final --forward 1` | Table S18 |
| [audit.txt](audit.txt) | `sim audit --players 4 --games 2000 --rollouts 400` | Result S14 |
| [exact-search.txt](exact-search.txt) | `sim endgame --cpu-games 6000 --budget 20000` | exact search near the end, Section S5 |
| [self-play.txt](self-play.txt) | `sim selfplay --players 4 --iters 6 --cpu-games 20000` | self-play and the learned value, Section S5 |
| [score-table.txt](score-table.txt) | `python tools/score_gap.py --k 2 3 4` | Table S19 |
| [bound.txt](bound.txt) | `sim bound --players N --games 10000 --budget 20000, for N = 4 and 2` | Section S8-D |
| [bound-penalty-keep-0.3.txt](bound-penalty-keep-0.3.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 0.3` | Section S8-D |
| [bound-penalty-keep-0.5.txt](bound-penalty-keep-0.5.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 0.5` | Section S8-D |
| [bound-penalty-keep-0.7.txt](bound-penalty-keep-0.7.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 0.7` | Section S8-D |
| [bound-penalty-keep-1.txt](bound-penalty-keep-1.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 1` | Section S8-D |
| [bound-penalty-mine-0.5.txt](bound-penalty-mine-0.5.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 0.5 --mine 1` | Section S8-D |
| [bound-penalty-mine-1.txt](bound-penalty-mine-1.txt) | `sim bound --part penalty --players 4 --games 400 --cap 300000 --near 1 --keep 1 --mine 1` | Section S8-D |

## Decision trees and targets

| File | Command | Used for |
|---|---|---|
| [distil.txt](distil.txt) | `sim distil --games 200000` | the decisions of the benchmark player, with sigma_0 |
| [trees-fit.txt](trees-fit.txt) | `python tools/distil.py` | the trees fitted to them |
| [trees-4.txt](trees-4.txt) | `sim trees --games 500000` | Table S16 |
| [trees-3.txt](trees-3.txt) | `sim trees --players 3` | rule 3(c) with other numbers of players |
| [trees-5.txt](trees-5.txt) | `sim trees --players 5` | rule 3(c) with other numbers of players |
| [trees-6.txt](trees-6.txt) | `sim trees --players 6` | rule 3(c) with other numbers of players |
| [trees-7.txt](trees-7.txt) | `sim trees --players 7` | rule 3(c) with other numbers of players |
| [trees-8.txt](trees-8.txt) | `sim trees --players 8` | rule 3(c) with other numbers of players |
| [trees-4-field.txt](trees-4-field.txt) | `sim trees --players 4 --field card` | the same against sigma_0 |
| [rule-3c.txt](rule-3c.txt) | `sim trees --players 4 --dir (hand-made trees)` | the limit in rule 3(c), Section S6 |
| [distil-advanced.txt](distil-advanced.txt) | `sim distil --players 4 --games 200000 --base advanced` | the same with the advanced rules |
| [trees-fit-advanced.txt](trees-fit-advanced.txt) | `python tools/distil.py --dir sim-cache/distil/p4-advanced` | the trees fitted to them |
| [trees-advanced.txt](trees-advanced.txt) | `sim trees --players 4 --base advanced --games 1000000 --seed 2026` | what the advanced rules miss, Section S9 |
| [trees-advanced-by-hand.txt](trees-advanced-by-hand.txt) | `sim trees --players 4 --base advanced --games 1000000 --seed 2026 --dir (hand-made trees)` | the three rules tried by hand, Section S9 |
| [targets-a.txt](targets-a.txt) | `sim levels --part targets --players 4 --games 400000` | Table S17 |
| [targets-b.txt](targets-b.txt) | `sim levels --part targets --players 4 --games 400000 --seed 132` | Table S17, a second set of deals |
| [freeze-players.txt](freeze-players.txt) | `sim levels --part freeze --players 3,4,5,6,7,8 --games 500000` | the Freeze rule by number of players |
| [freeze-best.txt](freeze-best.txt) | `sim levels --part freeze --players 4 --games 1000 --best-games 25000 --seed 143` | the Freeze rule in the benchmark player |

## Other opponents

| File | Command | Used for |
|---|---|---|
| [robust-2.txt](robust-2.txt) | `sim robust --players 2 --games 1000000` | Table S21 |
| [robust-3.txt](robust-3.txt) | `sim robust --players 3 --games 1000000` | Table S21 |
| [robust-4.txt](robust-4.txt) | `sim robust --players 4 --games 1000000` | Table S21, Result 22 |
| [robust-6.txt](robust-6.txt) | `sim robust --players 6 --games 1000000` | Table S21 |
| [robust-8.txt](robust-8.txt) | `sim robust --players 8 --games 1000000` | Table S21 |
| [exploit.txt](exploit.txt) | `sim exploit --players 4 --cpu-games 20000` | Table S22, Result 23 |
| [mix.txt](mix.txt) | `sim mix --players 4 --iters 6 --min-gain 0.0005 --best-games 25000` | Table S23, Result 24 |

## Three levels, counting and people

| File | Command | Used for |
|---|---|---|
| [levels.txt](levels.txt) | `sim levels --part eval --games 1000000` | Table S24 |
| [simple-rules-2.txt](simple-rules-2.txt) | `sim levels --part design --players 2 --games 2000000` | Table S25 |
| [simple-rules-4.txt](simple-rules-4.txt) | `sim levels --part design --players 4 --games 2000000` | Table S25 |
| [counting-4.txt](counting-4.txt) | `sim counting --players 4 --cpu-games 0 --games 2000000 --base final` | Table S26 |
| [card-count-by-hand.txt](card-count-by-hand.txt) | `sim levels --part printed` | the count as the strategy card prints it, Section S9-B, and the last row of the table on the card |
| [counting-variants-4.txt](counting-variants-4.txt) | `sim counting --part variants --players 4 --games 2000000 --base final` | Table S26 |
| [counting-2.txt](counting-2.txt) | `sim counting --part e3 --players 2 --games 1000000 --base final` | Section S9-B |
| [counting-3.txt](counting-3.txt) | `sim counting --part e3 --players 3 --games 1000000 --base final` | Section S9-B |
| [counting-6.txt](counting-6.txt) | `sim counting --part e3 --players 6 --games 1000000 --base final` | Section S9-B |
| [counting-8.txt](counting-8.txt) | `sim counting --part e3 --players 8 --games 1000000 --base final` | Section S9-B |
| [chart-fit.txt](chart-fit.txt) | `sim levels --part chart --players 4` | Table S27 |
| [chart-2.txt](chart-2.txt) | `sim levels --part chart --players 2 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-3.txt](chart-3.txt) | `sim levels --part chart --players 3 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-4.txt](chart-4.txt) | `sim levels --part chart --players 4 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-5.txt](chart-5.txt) | `sim levels --part chart --players 5 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-6.txt](chart-6.txt) | `sim levels --part chart --players 6 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-7.txt](chart-7.txt) | `sim levels --part chart --players 7 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [chart-8.txt](chart-8.txt) | `sim levels --part chart --players 8 --games 1000000 --chart -4,1,4,6,20/-4,-1,0,2,20/-8,-3,6,3,-6/-11,-6,-6,-6,-3` | Section S9-C |
| [all-options.txt](all-options.txt) | `sim whatif --players 4 --games 4000 --rollouts 2000` | every option at every decision, Section S9 |
| [people.txt](people.txt) | `sim levels --part bold --best-games 25000` | Table S29 |
| [match.txt](match.txt) | `sim levels --part match --games 1000000 --best-games 25000` | Table S30 |

## Published strategies

| File | Command | Used for |
|---|---|---|
| [others-claims.txt](others-claims.txt) | `sim others --part claims --games 400000` | results that their authors report, Section S10 |
| [others-fields-2.txt](others-fields-2.txt) | `sim others --part fields --players 2 --games 250000` | Table S28 |
| [others-fields-3.txt](others-fields-3.txt) | `sim others --part fields --players 3 --games 250000` | Table S28 |
| [others-fields-4.txt](others-fields-4.txt) | `sim others --part fields --players 4 --games 250000` | Table S28, Table VI |
| [others-fields-5.txt](others-fields-5.txt) | `sim others --part fields --players 5 --games 150000` | Table S28 |
| [others-fields-6.txt](others-fields-6.txt) | `sim others --part fields --players 6 --games 150000` | Table S28 |
| [others-fields-8.txt](others-fields-8.txt) | `sim others --part fields --players 8 --games 80000` | Table S28 |
| [others-pool-2.txt](others-pool-2.txt) | `sim others --part pool --players 2 --games 250000` | Table S28 |
| [others-pool-3.txt](others-pool-3.txt) | `sim others --part pool --players 3 --games 250000` | Table S28 |
| [others-pool-4.txt](others-pool-4.txt) | `sim others --part pool --players 4 --games 250000` | Table S28, Table VI |
| [others-pool-5.txt](others-pool-5.txt) | `sim others --part pool --players 5 --games 150000` | Table S28 |
| [others-pool-6.txt](others-pool-6.txt) | `sim others --part pool --players 6 --games 150000` | Table S28 |
| [others-pool-8.txt](others-pool-8.txt) | `sim others --part pool --players 8 --games 80000` | Table S28 |
| [others-duel.txt](others-duel.txt) | `sim others --part duel --players 2 --games 100000` | one against one, Section S10 |
| [others-blends-2.txt](others-blends-2.txt) | `sim others --part blends --players 2 --games 500000` | ideas of others in our rules, Section S9-D |
| [others-blends-4.txt](others-blends-4.txt) | `sim others --part blends --players 4 --games 500000` | ideas of others in our rules, Section S9-D |
| [others-blends-6.txt](others-blends-6.txt) | `sim others --part blends --players 6 --games 250000` | ideas of others in our rules, Section S9-D |
| [others-late-2.txt](others-late-2.txt) | `sim others --part late --players 2 --games 1600000 --seed 771133` | the two best of these, Section S9-D |
| [others-late-3.txt](others-late-3.txt) | `sim others --part late --players 3 --games 1600000 --seed 771133` | the two best of these, Section S9-D |
| [others-late-4.txt](others-late-4.txt) | `sim others --part late --players 4 --games 1600000 --seed 771133` | the two best of these, Section S9-D |
| [others-late-6.txt](others-late-6.txt) | `sim others --part late --players 6 --games 1600000 --seed 771133` | the two best of these, Section S9-D |

## Luck, seats and length

| File | Command | Used for |
|---|---|---|
| [questions.txt](questions.txt) | `sim questions --games 4000000 --best-games 40000 --length-games 2000000 --comeback-games 8000000` | Table S31, Table S33, length |
| [skill-best.txt](skill-best.txt) | `sim questions --part skill --games 4000000 --best-games 400000` | Table S31, rows of the benchmark player |
| [seats.txt](seats.txt) | `sim questions --part seats --seat-games 40000000` | Table S32 |

## Two smaller games

| File | Command | Used for |
|---|---|---|
| [solo.txt](solo.txt) | `sim solo --games 1000000` | Table S10 |
| [duel-optimal.txt](duel-optimal.txt) | `sim duel --rule optimal` | Table S11 |
| [duel-numbers-only-rule.txt](duel-numbers-only-rule.txt) | `sim duel --rule proven` | Table S12 |
| [duel-without-3c.txt](duel-without-3c.txt) | `sim duel --rule card2` | Table S12 |
| [duel-heuristic.txt](duel-heuristic.txt) | `sim duel --rule card3` | Table S12 |
| [certify-solo.txt](certify-solo.txt) | `certify solo` | Proposition 27 |
| [certify-duel.txt](certify-duel.txt) | `certify duel` | Proposition 28 |
| [certify-digits.txt](certify-digits.txt) | `read from the files that certify saves` | twelve decimals of the bounds, Section S4-D |
| [certify-duel-heuristic.txt](certify-duel-heuristic.txt) | `certify duel --rule card3` | the best reply to the heuristic |

## Checks

| File | Command | Used for |
|---|---|---|
| [replay-1.txt](replay-1.txt) | `sim trace --games 20000, then python tools/reference/flip7_ref.py FILE` | the second implementation with its own reading |
| [replay-2.txt](replay-2.txt) | `sim trace --games 50000 --seed 2, then the same` | the same, other games |
| [replay-1-same-reading.txt](replay-1-same-reading.txt) | `as replay-1, with --nested-bust-cancels` | both with the same reading |
| [replay-2-same-reading.txt](replay-2-same-reading.txt) | `as replay-2, with --nested-bust-cancels` | both with the same reading |
| [lean-build.txt](lean-build.txt) | `lake build` | the hour-long check of the full round |
| [lean-build-2.txt](lean-build-2.txt) | `lake build` | the other files; only the lines with times |
| [lean-axioms.txt](lean-axioms.txt) | `lake env lean Axioms.lean` | the axioms behind the theorems that are cited |
| [tests.txt](tests.txt) | `cargo test --workspace --release` | all tests |

The data of Figure 1 are in `hit-share.dat`, written by `sim analyze --data FILE`.
