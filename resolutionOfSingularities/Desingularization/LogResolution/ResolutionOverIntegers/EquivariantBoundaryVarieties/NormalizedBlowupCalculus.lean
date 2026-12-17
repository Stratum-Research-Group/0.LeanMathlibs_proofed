import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupIsVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupCalculus
universe u
variable (k : Type u) [CommRing k]

theorem normalizedBlowupCalculus_of_normalizedBlowupProperties (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) :
    NormalizedBlowupCalculus k where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pullback_iff_liesOver hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_idealMul hB hV hI hN hW hIi hJi, by rw [idealMul_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_idealIntegralClosure_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_idealPow hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_trans h1 h2
  icl_test := fun hW hM hL hR => mem_idealIntegralClosure_iff_forall_dominates hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  isVariety_normalizedBlowup := normalizedBlowupIsVariety_of_normalizedBlowupProperties hB hV hI hN hP

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
