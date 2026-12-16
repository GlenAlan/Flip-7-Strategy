import CardProofs

/-!
# The axioms behind the theorems of the paper and the supplement

Not part of `lake build`. After it, run `lake env lean Axioms.lean`.
-/

/-! Marked "proved": only `propext`, `Classical.choice` and `Quot.sound`. -/

#print axioms CardProofs.StopProblem.greedy_optimal
#print axioms CardProofs.StopProblem.opt_draw_of_no_loss
#print axioms CardProofs.StopProblem.ola_optimal
#print axioms CardProofs.StopProblem.forced_le_opt
#print axioms CardProofs.StopProblem.forced_eq_opt_iff
#print axioms CardProofs.fixedPoint_Icc
#print axioms CardProofs.DecProblem.val_eq_opt_of_no_gain
#print axioms CardProofs.DecProblem.opt_eq_of_certificate
#print axioms CardProofs.Numbers.stopSet_iff
#print axioms CardProofs.Numbers.rule_optimal
#print axioms CardProofs.Numbers.fullDeck_optimal
#print axioms CardProofs.Luck.la_optimal_iff_logConcave
#print axioms CardProofs.Luck.bonus_example
#print axioms CardProofs.Luck.double_example
#print axioms CardProofs.Luck.secondChance_example
#print axioms CardProofs.Luck.double_la_optimal
#print axioms CardProofs.Luck.pig_hold_at_twenty
#print axioms CardProofs.Numbers.bonus_hurts
#print axioms CardProofs.Numbers.bonus_hurts_strictly
#print axioms CardProofs.Numbers.bonus_hurts_from_start
#print axioms CardProofs.ModelR.free_draw_optimal
#print axioms CardProofs.ModelR.flip_three_le
#print axioms NumbersRound.below_26_iff
#print axioms NumbersRound.one_decision
#print axioms NumbersRound.head_to_head
#print axioms Race.winShare_of_indep
#print axioms Race.cert_sound

/-! Marked "checked": one more axiom for each check run as compiled code. -/

#print axioms CardProofs.ModelR.opt_start_bounds
#print axioms CardProofs.ModelR.stop25_bounds
#print axioms CardProofs.ModelR.thresholds_bounds
#print axioms CardProofs.ModelR.lookAhead_bounds
#print axioms CardProofs.ModelR.numbersRule_bounds
#print axioms CardProofs.ModelR.steep_bounds
#print axioms CardProofs.ModelR.stop25plain_bounds
#print axioms FullRound.steep_iff
#print axioms FullRound.steep_share_digits
#print axioms FullRound.tau_scores_more_steep_wins_more
#print axioms FullRound.rho_never_best
#print axioms FullRound.twenty_loses_to_twentynine
