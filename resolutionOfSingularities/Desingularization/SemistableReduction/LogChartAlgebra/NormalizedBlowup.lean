import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupVariety
namespace Desingularization.SemistableReduction.BirationalAlgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupProperties
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupProperties_of_seminormPointProperties (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupChartDescription k) (hP : SeminormPointProperties k) :
    NormalizedBlowupProperties k where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt_pull hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pull_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_mulIdeal hB hV hI hN hW hIi hJi, by rw [mulIdeal_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_integralClosure_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_powIdeal hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isProperBirational_comp h1 h2
  icl_test := fun hW hM hL hR => mem_integralClosure_iff_forall_dominates hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isProperBirational hB hV hW hM hR
  isVariety := normalizedBlowupIsVariety hB hV hI hN hP

end Desingularization.SemistableReduction.BirationalAlgebra
