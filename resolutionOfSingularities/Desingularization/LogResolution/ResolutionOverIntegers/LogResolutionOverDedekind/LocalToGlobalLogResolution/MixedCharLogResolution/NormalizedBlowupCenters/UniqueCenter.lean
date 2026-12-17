import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.MonomialSubmodules
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses Submodule
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantBoundaryVariety k K j}

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = (R : Set K) := by
  ext x
  refine ⟨fun h => mem_of_mem_span (S := R) (by simp) x h, fun h => mem_span_singleton.2 ⟨⟨x, h⟩, mul_one x⟩⟩

theorem exists_finite_generators_of_isCoherentIdeal {W : PointSpace k K} (hW : F.G.IsCoveredByHomogeneousCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ R ∧ (∃ f ∈ T, f ≠ 0) ∧ J R = spanIn R T := by
  obtain ⟨A, a, -, b, c⟩ := hW R hR
  obtain ⟨T, t1, t2, t3, t4⟩ := hJ A a c
  refine ⟨T, t1, t2.trans ?_, t3, t4 R b⟩
  obtain ⟨p, -, rfl⟩ := b
  exact le_localizationAt A p

theorem subset_of_isCoherentIdeal {W : PointSpace k K} (hW : F.G.IsCoveredByHomogeneousCharts W) {J} (hJ : IsCoherentIdeal W J) {R} (hR : R ∈ W) : J R ⊆ R := by
  obtain ⟨T, -, a, -, e⟩ := exists_finite_generators_of_isCoherentIdeal hW hJ hR
  rw [e]
  exact mem_of_mem_span a

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses
