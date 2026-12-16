# CardProofs

Machine-checked proofs (Lean 4 + Mathlib) for the paper and its supplement in
[docs/paper](../../docs/paper).

| File | Contents |
|---|---|
| `CardProofs/Stopping.lean` | Finite-horizon stopping problems: backward induction is optimal (`val_le_opt`, `greedy_optimal`); one-step look-ahead is optimal when the problem is monotone (`ola_optimal`); a draw that cannot lower the stop payoff is optimal (`opt_draw_of_no_loss`); a forced draw never helps (`forced_le_opt`). |
| `CardProofs/Supplement.lean` | Two facts used in the supplement: a forced draw costs nothing exactly when drawing is optimal at every forced draw that can occur (`forced_eq_opt_iff`), and a contraction that maps a closed interval, or a pair of them, into itself has exactly one fixed point there, inside the image (`fixedPoint_Icc`, `fixedPoint_Icc_prod`), which is the last step of the interval-arithmetic bounds. |
| `CardProofs/Numbers.lean` | The numbers-only round. For every deck composition, without the seven-card bonus, the look-ahead test is `G <= s * D` (`stopSet_iff`), the problem is monotone (`monotone`), and "draw iff `s * D < G`" is optimal (`rule_optimal`). For the standard deck this reads `s (s - k + z) < 650 - sum n^2` (`fullDeck_rule`), with proven hit and stay thresholds (`hit_threshold`, `stay_threshold`). With the 15-point bonus the problem is not monotone (`bonus_not_monotone`). |
| `CardProofs/Decision.lean` | Finite decision problems with any finite set of actions (for example the whole game against a fixed field): backward induction is optimal (`val_le_opt`, `val_greedy`), and a policy that no single change of action improves is optimal (`val_eq_opt_of_no_gain`). |
| `CardProofs/Certificate.lean` | Bellman certificates: a table of values that satisfies the Bellman equation at every state, with a rank that every move lowers, is the optimal value (`opt_eq_of_certificate`). Checking it takes one pass over the states. |
| `CardProofs/ModelR.lean` | The single round (Model R, 4,194,476 states) as a decision problem. A table built inside Lean with exact fractions is checked as a certificate at every state, which proves that the best expected score of a round lies between 22.2317 and 22.2318 (`opt_start_bounds`), that no policy does better (`no_policy_beats`) and that the greedy policy attains it (`greedy_attains`). |
| `CardProofs/ModelRFacts.lean` | Two consequences in the encoded Model R: at every state where you hold a Second Chance or no numbers, hitting attains the optimal value (`hit_optimal_of_free`), and being forced to hit `m` times (a Flip Three) is worth at most the optimal value (`forced_le_V`), from a general fact about forced actions in any finite decision problem (`DecProblem.forced_le_opt`). |
| `CardProofs/PressYourLuck.lean` | When looking one card ahead is right, for any deck of number cards with a goal `w` (the points, the chance of winning with them, ...): it is optimal for every deck if and only if `w` is log-concave (`la_optimal_iff_logConcave`). Corollaries: powers of the score, a chance of winning with a log-concave distribution, cards that multiply the score (`double_la_optimal`), holding at 20 in the dice game Pig (`pig_hold_at_twenty`). Three small decks where it fails with a bonus, a doubling card or a Second Chance (`bonus_example`, `double_example`, `secondChance_example`). |
| `CardProofs/BonusSize.lean` | In the numbers-only round a bonus for seven cards makes looking one card ahead suboptimal, however small the bonus (`bonus_hurts`, `bonus_hurts_from_start`); above 48/53 points also when ties are broken by drawing (`bonus_hurts_strictly`). |
| `CardProofs/FreeDraws.lean` | In Model R a draw with no number card or with a Second Chance is optimal (`free_draw_optimal`), and a Flip Three never raises the optimal value (`flip_three_le`), by argument alone: no check over the states, only the standard axioms. |
| `CardProofs/PolicyValues.lean` | The expected scores of seven policies in Model R, to six or more decimals: the optimum, looking one card ahead, the thresholds 23/24/25/27/35 and -/27/29/31/40, stopping at 25 with and without the use of a Second Chance, and the numbers-only rule (`opt_bounds`, `lookAhead_bounds`, ...). |
| `CardProofs/Race/Basic.lean`, `Any.lean` | A race to a fixed total between players with independent scores, with shared ties, and the share of a player (`winShare`). It is the same for any independent scores with these distributions (`winShare_of_indep`). |
| `CardProofs/Race/Bound.lean`, `Upper.lean`, `Cert.lean` | Bounds for the share of one player against equal opponents, and a finite computation that proves a share above `1 / n` for every `n` from some point on (`cert_sound`). |
| `CardProofs/Race/Numbers*.lean` | The numbers-only round. Drawing below 26 wins more than the optimal rule in the race if and only if there are at least three players (`below_26_iff`), and one changed decision is enough to lose points and win more at any number of players (`one_decision`). Kernel only. |
| `CardProofs/Race/Full*.lean` | Model R. The thresholds 27, 29, 31, 40 win more than `1 / n` against players with the most points per round if and only if `n >= 4` (`steep_iff`); one policy does so for every `n >= 2` (`rho_never_best`); with four players the share is 25.59% (`steep_share_digits`). `FullData.lean` holds the score distributions, which `FullRace.lean` and `FullTau.lean` check. |

No file contains `sorry`. Most theorems depend only on Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`). The others also trust Lean's compiler, because a check over
millions of states runs as compiled code with `native_decide`. `#print axioms` then shows one
extra axiom for each such check, saying that the compiled check returned `true`:

| Files | Checks by compiled code |
|---|---|
| `ModelR.lean`, and `hit_optimal_of_free` and `forced_le_V` in `ModelRFacts.lean` | the certificate with exact fractions |
| `PolicyValues.lean` | the values of seven policies, rounded, with a proved bound for the rounding |
| `Race/FullRace.lean`, `FullTau.lean`, `FullIff.lean` | the optimal policy and the score distributions. The races themselves are checked by the kernel. |

Every step from "the check passed" to a theorem is checked by the kernel. After a build,
`lake env lean Axioms.lean` prints the axioms behind each theorem cited in the paper.

## Build

Install [elan](https://github.com/leanprover/elan), then:

```sh
cd proofs/CardProofs
lake exe cache get   # download prebuilt Mathlib (first time only)
lake build
```

A clean build prints `Build completed successfully`, with some warnings about style. `ModelR.lean`
takes far longer than the rest (about an hour of one CPU core for the certificate check), and it
slows down badly if other programs keep every core busy. `PolicyValues.lean` and
`Race/FullRace.lean` took about half an hour each on a busy machine, the rest a few minutes together.

Independent numerical checks: `proofs/check_numbers_only.py` in exact rational arithmetic,
`proofs/check_full_round.py` for Model R, and for the races `tools/race` and the crate
`crates/races`.
