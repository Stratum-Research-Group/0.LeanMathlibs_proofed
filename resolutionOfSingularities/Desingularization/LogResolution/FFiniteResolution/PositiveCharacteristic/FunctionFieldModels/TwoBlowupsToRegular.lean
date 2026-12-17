import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FunctionFieldModels.RankZeroGradingPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem one_mem_of_one_mem_pullback {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K} (hJ : IsCoherentIdeal X J) {R R₀ : Subalgebra k K}
    (hR : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsLocalSubalgebra R) (hR₀ : R₀ ∈ X) (hd : Dominates R R₀) (h : (1 : K) ∈ pullback X J R) : (1 : K) ∈ J R₀ := by
  rw [pullback_eq_spanIn_of_dominates hX hR hR₀ hd] at h
  by_contra h1
  have hsub : J R₀ ⊆ nonUnitsIn R := fun f hf => hd.2 ⟨idealSheaf_subset_of_mem hX hJ hR₀ hf, fun hu => h1 (by
    rw [← spanIn_idealSheaf_eq hX hJ hR₀]
    exact one_mem_spanIn_of_inv_mem (Submodule.subset_span hf) hu.2.1 hu.2.2)⟩
  have h2 : (1 : K) ∈ spanIn R (nonUnitsIn R) := Submodule.span_mono hsub h
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hR] at h2
  exact h2.2 (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_one R)

theorem one_mem_spanIn_of_one_mem_radicalIn {R : Subalgebra k K} {I : Set K} (h : (1 : K) ∈ radicalIn R I) : (1 : K) ∈ spanIn R I := by
  obtain ⟨-, n, hn⟩ := h
  rwa [one_pow] at hn

end Desingularization.LogResolution.FFiniteRings.PDegree.FunctionFieldModels.ValuationCenters
