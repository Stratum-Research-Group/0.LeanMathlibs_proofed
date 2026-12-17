import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.NormalizedBlowupNormality
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizedBlowupUniversalProperties
universe u
variable (k : Type u) [CommRing k]

theorem normalizedBlowupUniversalProperties_of_normalizedBlowupProperties (hB : SpecAxioms k) (hV : NormalVarietyAxioms k) (hI : IdealSheafAxioms k) (hC : IntegralClosureAxioms k) (hN : NormalizedBlowupProperties k) (hP : LocalSeminormProperties k) :
    NormalizedBlowupUniversalProperties k where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_idealMul_eq_normalizedBlowup_pullback hB hV hI hN hW hIi hJi, by rw [idealMul_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_idealIntegralClosure_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_idealPow_of_pos hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_comp h1 h2
  icl_test := fun hW hM hL hR => mem_idealIntegralClosure_iff_forall_dominates hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  normalizedBlowup_isNormalVariety := normalizedBlowupIsNormalVariety hB hV hI hN hP

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
