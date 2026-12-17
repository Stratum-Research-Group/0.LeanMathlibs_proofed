import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.NormalizedBlowupCenter
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupUniversalProperties_of_valuativePoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) :
    NormalizedBlowupUniversalProperties k where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_mulIdeal hB hV hI hN hW hIi hJi, by rw [mulIdeal_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_powIdeal hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_trans h1 h2
  icl_test := fun hW hM hL hR => mem_integralClosure_iff_forall_dominates hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  normalizedBlowupVariety := normalizedBlowupIsVariety hB hV hI hN hP

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
