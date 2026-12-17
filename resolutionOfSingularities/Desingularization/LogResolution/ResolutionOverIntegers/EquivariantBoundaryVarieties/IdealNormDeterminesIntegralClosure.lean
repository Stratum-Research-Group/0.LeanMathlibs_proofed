import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupMembership
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ModelProperties
universe u
variable (k : Type u) [CommRing k]

theorem eqIntegralClosureOfEqIdealNorm_of_valuativeCriterion (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hVT : ValuativeCriterion k) (hN : NormalizedBlowupProperties k)
    (hN2 : NormalizedBlowupCalculus k) (hPt : ValuativePointProperties k) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EqIntegralClosureOfEqIdealNorm k :=
  fun _ _ _ _ _ _ _ _ _ _ hW hA hIi hJi hn =>
    idealIntegralClosure_normalizedBlowup_eq_of_idealNorm_eq hB hV hI hIc hVT hN hN2 hPt hW hA hIi hJi hn

theorem blowupOpenOfIdealNormEq_of_blowupBlowupEqBlowupMul (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hVT : ValuativeCriterion k)
    (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupCalculus k) (hPt : ValuativePointProperties k) (hCG : ExtensionByClosure k) (hBC : BlowupBlowupEqBlowupMul k) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BlowupOpenOfIdealNormEq k :=
  fun _ _ _ _ _ _ _ _ _ _ _ hW hJ1 hJ2 hc hsub hA hpc hn =>
    ⟨fun _ hy =>
      mem_normalizedBlowup_of_idealNorm_eq_mul hB hV hI hIc hII hVT hN hN2 hPt hCG hBC hW hJ1 hJ2 hc hsub hA hpc hn hy, hA.2⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
