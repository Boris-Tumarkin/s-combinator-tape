/-
Axiom audit.  `lake env lean STape/Audit.lean` prints, for each main theorem, the axioms it
depends on.  Only the standard axioms (propext, Classical.choice, Quot.sound) may appear.
-/
import STape
open STape

-- Stage 1
#print axioms lemma0_persist
#print axioms istep_diamond
#print axioms lemma0_return
#print axioms lemma0_maximal
#print axioms lemma0_no_infinite
#print axioms value_unique
#print axioms eval_iff
#print axioms lemma1_sealed
#print axioms lemma1_bad
#print axioms sealed_bad
#print axioms lemma4_step
#print axioms lemma4
#print axioms lemma4_subterm
#print axioms lemma5_rf
#print axioms lemma5_root
#print axioms lemma5_both
#print axioms RightFailing.not_innermost

-- Stage 2
#print axioms lemma2_1
#print axioms lemma2_1_P_left
#print axioms lemma2_1_P_right
#print axioms lemma2_1_menu
#print axioms lemma2_2_D
#print axioms lemma2_2_G
#print axioms lemma2_3
#print axioms lemma2_4
#print axioms lemma2_4_count
#print axioms lemma2_4_wrapped
#print axioms Perm.persist
#print axioms row01_boundary
#print axioms row02_menu
#print axioms row03_K
#print axioms row04_J
#print axioms row05_L
#print axioms row06_seekP
#print axioms row07_seekD
#print axioms row08_seekFork
#print axioms row09_bareCell
#print axioms row10_wrappedCell
#print axioms row11_bareUnderD
#print axioms row12_tagPos
#print axioms row13_tagZero
#print axioms row14_emptyPop
#print axioms row15_restartG
#print axioms row16_restartFork
#print axioms row17_restartD
#print axioms row18_restartEnvFork
#print axioms row19_restartP
#print axioms lemma3

-- Stage 3
#print axioms cross_cfg
#print axioms lemma6
#print axioms lemma6_test
#print axioms fork2
#print axioms sound_go
#print axioms sound_plain
#print axioms sound_guarded
#print axioms Cert.holds
#print axioms Cert.ired
#print axioms complete_go
#print axioms complete
#print axioms complete_permanent
#print axioms head_factor
#print axioms lemma3a
#print axioms HRed.pair_unique

-- Stage 4
#print axioms TM.halts_iff
#print axioms IRun.cofinal
#print axioms ticks_cofinal
#print axioms regular_holds
#print axioms Machine.accepts_regular
#print axioms encode_leaves_le
#print axioms TM.H_regular
#print axioms TM.Hplus_regular
#print axioms TM.theorem1_sound
#print axioms TM.theorem1_fair
#print axioms TM.theorem1_fair_iff
#print axioms TM.theorem1_ticks
#print axioms TM.theorem1_ticks_stay
#print axioms TM.theorem1_halting
#print axioms TM.theorem2
#print axioms TM.theorem2_statement
#print axioms encode_fails
#print axioms encode_reduct_steps