import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationOfStructures
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem spanIn_top_eq_univ {S : Set K} (h : (1 : K) ∈ spanIn (⊤ : Subalgebra Λ K) S) :
    spanIn (⊤ : Subalgebra Λ K) S = Set.univ := by
  refine Set.eq_univ_of_forall fun w => ?_
  have := (Submodule.span (⊤ : Subalgebra Λ K) S).smul_mem (⟨w, trivial⟩ : (⊤ : Subalgebra Λ K)) h
  have e : (⟨w, trivial⟩ : (⊤ : Subalgebra Λ K)) • (1 : K) = w := by show w * 1 = w; exact mul_one w
  rw [e] at this; exact this

theorem one_mem_spanIn_top_of_ne_zero {S : Set K} {z : K} (hz : z ∈ S) (h0 : z ≠ 0) :
    (1 : K) ∈ spanIn (⊤ : Subalgebra Λ K) S := by
  have := (Submodule.span (⊤ : Subalgebra Λ K) S).smul_mem (⟨z⁻¹, trivial⟩ : (⊤ : Subalgebra Λ K))
    (Submodule.subset_span hz)
  have e : (⟨z⁻¹, trivial⟩ : (⊤ : Subalgebra Λ K)) • z = 1 := by
    show z⁻¹ * z = 1; exact inv_mul_cancel₀ h0
  rw [e] at this; exact this

theorem nonUnitsIn_top : nonUnitsIn (⊤ : Subalgebra Λ K) = spanIn (⊤ : Subalgebra Λ K) (Set.range (Fin.elim0 : Fin 0 → K)) := by
  ext f
  unfold spanIn; rw [Set.range_eq_empty, Submodule.span_empty]
  simp only [SetLike.mem_coe, Submodule.mem_bot]
  constructor
  · intro hf; by_contra h; exact hf.2 (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_top h)
  · rintro rfl; exact ⟨trivial, fun h => h.2.1 rfl⟩

theorem ringKrullDim_top : ringKrullDim (⊤ : Subalgebra Λ K) = ((0 : ℕ) : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv (Subalgebra.topEquiv (R := Λ) (A := K)).toRingEquiv,
    ringKrullDim_eq_zero_of_field]; rfl

theorem isStrictNormalCrossingsPrincipal_top {π : IdealSheaf Λ K} {z : K} (hz : z ∈ π ⊤) (h0 : z ≠ 0)
    (hsp : π ⊤ = spanIn (⊤ : Subalgebra Λ K) (π ⊤)) : IsStrictNormalCrossingsPrincipal π ⊤ := by
  have h1 : (1 : K) ∈ π ⊤ := by rw [hsp]; exact one_mem_spanIn_top_of_ne_zero hz h0
  refine ⟨Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogCoordinates.exists_logCoordinates_of_regular_of_one_mem (Fin.elim0 : Fin 0 → K) (fun i => i.elim0) nonUnitsIn_top ringKrullDim_top h1, 1, ?_⟩
  rw [hsp, spanIn_top_eq_univ (by rw [← hsp]; exact h1), spanIn_top_eq_univ (S := {1}) (Submodule.subset_span (Set.mem_singleton 1))]
end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.VarietyOfWholeSpace
