import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncLocusOfRegularParameters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.OpenLogRegularLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem exists_away_one_mem_of_one_mem (hB : ChartAxioms k) {π : IdealSheaf k K} {A R : Subalgebra k K} {S : Set K} (hA : IsNormalAffineChart A)
    (hR : R ∈ spec A) (hg : IsGeneratedOn A π S) (h1 : (1 : K) ∈ π R) :
    ∃ s ∈ A, IsUnitIn R s ∧ ∀ R' ∈ spec (away A s), (1 : K) ∈ π R' := by
  rw [hg.2 R hR] at h1
  obtain ⟨b, hbA, hbU, hb⟩ := (hB.span_loc (hB.spec_iff.1 hR).2).1 h1
  refine ⟨b, hbA, hbU, fun R' hR' => ?_⟩
  rw [(hB.away_chart hA hbA hbU.2.1).2] at hR'
  obtain ⟨hR'A, hbU'⟩ := hR'
  have hAR' : A ≤ R' := (hB.spec_iff.1 hR'A).2.1
  rw [hg.2 R' hR'A]
  rw [mul_one] at hb
  have hb' : b ∈ spanIn R' S := spanIn_subset_spanIn_of_le hAR' S hb
  have e : (1 : K) = (⟨b⁻¹, hbU'.2.2⟩ : R') • b := by
    show (1 : K) = b⁻¹ * b
    rw [inv_mul_cancel₀ hbU'.2.1]
  rw [e]
  unfold spanIn at hb' ⊢
  rw [SetLike.mem_coe] at hb' ⊢
  exact Submodule.smul_mem _ _ hb'

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood
