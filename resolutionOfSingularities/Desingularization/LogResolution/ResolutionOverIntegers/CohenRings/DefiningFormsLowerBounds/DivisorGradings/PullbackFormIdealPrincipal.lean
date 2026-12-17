import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PullbackFormIdealGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.AmbientChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.PullbackFormIdeal
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.pullbackFormIdealPrincipal (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : PullbackFormIdealPrincipal Λ p κ red s t φ := by
  intro hW S j H ym d P hP ⟨a0, ha0, y0, hy0, hne⟩
  haveI : IsNoetherianRing Λ := hW.noeth
  have hB := chartAxioms_of_isNoetherianRing Λ
  have hG : GradingProperties Λ := gradingProperties_of_chartAxioms Λ hB
  have hI : IdealSheafProperties Λ := idealSheafProperties_of_varietyProperties hB hG (varietyProperties_of_gradingProperties Λ hB hG)
  have hloc : ∀ R ∈ H.F.X, ∃ A : Subalgebra Λ H.K, ToricExtension.IsNormalAffineChart A ∧ H.F.G.IsHomogeneous A ∧ R ∈ spec A ∧ spec A ⊆ H.F.X :=
    H.F.inv
  refine ⟨?_, ?_, fun R hR => exists_index_residueMap_coordinate_div_mem ym hR, ?_⟩
  · apply hI.loc
    intro R hR
    obtain ⟨A, hAc, hAi, hRA, hsub⟩ := hloc R hR
    refine ⟨A, homogeneousSections ym d P A, hAc, hRA, isGeneratedOn_pullbackFormIdeal_homogeneousSections hG ym hP hAi hsub, ?_⟩
    obtain ⟨a, hya⟩ := exists_index_residueMap_coordinate_div_mem ym (hsub hRA)
    obtain ⟨h, _, _, hU, hm⟩ := exists_isHomogeneous_unit_mul_mem_homogeneousSections hG ym hP hAi hsub hRA hya
    exact ⟨_, hm, mul_ne_zero hU.2.1 (map_dehomogenize_ne_zero ym hP (ratio_mem_domain ym hya) ha0 y0 hy0 hne)⟩
  · apply hI.inv_loc
    intro R hR
    obtain ⟨A, hAc, hAi, hRA, hsub⟩ := hloc R hR
    exact ⟨A, homogeneousSections ym d P A, hAc, hAi, hRA, isGeneratedOn_pullbackFormIdeal_homogeneousSections hG ym hP hAi hsub, fun f hf => hf.2.1⟩
  · intro R hR a hya
    exact ⟨formQuotientByCoordinatePow ym hP a (ratio_mem_domain ym hya), rfl, map_dehomogenize_ne_zero ym hP (ratio_mem_domain ym hya) ha0 y0 hy0 hne, pullbackFormIdeal_eq_span_dehomogenize ym hP hR hya⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
