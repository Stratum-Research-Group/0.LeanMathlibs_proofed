import Desingularization.SemistableReduction.SameTranscendenceDegree.TaylorMapSeries
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.GoodCharts
namespace TaylorExpansion
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {l : IntermediateField k Ω} {S : MonomialChart w l} {θ : Ω} {G : (MvPolynomial S.CoordinateIndex k)[X]} {i : S.CoordinateIndex}
  {w₀ θ₀ U' : Ω}

noncomputable def extendedSubalgebra (S : MonomialChart w l) (i : S.CoordinateIndex) (θ w₀ θ₀ U' : Ω) : Subalgebra k Ω :=
  localizationAtCenterSubalgebra w (Algebra.adjoin k (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S i w₀))))))

theorem root_mem_extendedSubalgebra : θ ∈ extendedSubalgebra S i θ w₀ θ₀ U' :=
  mem_centerSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_insert _ _))

theorem updatedRoot_mem_extendedSubalgebra : θ₀ ∈ extendedSubalgebra S i θ w₀ θ₀ U' :=
  mem_centerSubalgebra_of_mem (Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))

theorem uPrime_mem_extendedSubalgebra : U' ∈ extendedSubalgebra S i θ w₀ θ₀ U' :=
  mem_centerSubalgebra_of_mem (Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))))

theorem updateCoord_mem_extendedSubalgebra (j : S.CoordinateIndex) : updateCoord S i w₀ j ∈ extendedSubalgebra S i θ w₀ θ₀ U' :=
  mem_centerSubalgebra_of_mem (Algebra.subset_adjoin
    (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩))))

theorem replacementCoord_mem_extendedSubalgebra : w₀ ∈ extendedSubalgebra S i θ w₀ θ₀ U' := by
  have := updateCoord_mem_extendedSubalgebra (S := S) (i := i) (θ := θ) (w₀ := w₀) (θ₀ := θ₀) (U' := U') i
  rwa [updateCoord_self] at this

theorem boundaryScaleAt_mem_extendedSubalgebra : boundaryScaleAt S i w₀ ∈ extendedSubalgebra S i θ w₀ θ₀ U' := by
  rcases boundaryScaleAt_eq_or_eq_one S i w₀ with hn | hn <;> rw [hn]
  · exact replacementCoord_mem_extendedSubalgebra
  · exact one_mem _

theorem pointSubalgebra_le_extendedSubalgebra : pointSubalgebra S i w₀ θ₀ ≤ extendedSubalgebra S i θ w₀ θ₀ U' := by
  apply centerSubalgebra_mono
  apply Algebra.adjoin_mono
  rintro y (rfl | hy)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
  · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hy))

namespace TaylorHypotheses
variable (h : TaylorHypotheses S θ G i w₀ θ₀ U')
include h

theorem localRing_le_extendedSubalgebra : S.R ≤ extendedSubalgebra S i θ w₀ θ₀ U' := by
  rw [h.std.2.2.2.2]
  apply centerSubalgebra_mono
  apply Algebra.adjoin_le
  rintro y (rfl | ⟨j, rfl⟩)
  · exact Algebra.subset_adjoin (Set.mem_insert _ _)
  · by_cases hj : j = i
    · subst hj
      rw [h.ti]
      have hw0 : w₀ ∈ Algebra.adjoin k
          (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S j w₀))))) := by
        have : updateCoord S j w₀ j ∈ Algebra.adjoin k
            (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S j w₀))))) :=
          Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
            (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
        rwa [updateCoord_self] at this
      have hU : U' ∈ Algebra.adjoin k
          (insert θ (insert θ₀ (insert U' (Set.range (updateCoord S j w₀))))) :=
        Algebra.subset_adjoin
          (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      refine add_mem hw0 (mul_mem ?_ hU)
      rcases boundaryScaleAt_eq_or_eq_one S j w₀ with hn | hn <;> rw [hn]
      · exact hw0
      · exact one_mem _
    · rw [← updateCoord_of_ne S w₀ hj]
      exact Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
        (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))

omit h in
theorem valuation_le_one_of_mem_extendedSubalgebra_of_generators (hw : ImmediateExtensions.IsTrivialOnBase k Ω w)
    (hB : ∀ x ∈ insert θ (insert θ₀ (insert U' (Set.range (updateCoord S i w₀)))), w x ≤ 1) :
    ∀ x ∈ extendedSubalgebra S i θ w₀ θ₀ U', w x ≤ 1 :=
  fun _ hx => valuation_le_one_of_mem_centerSubalgebra (valuation_le_one_of_mem_adjoin hw hB) hx

theorem valuation_le_one_of_mem_extendedSubalgebra (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ∀ x ∈ extendedSubalgebra S i θ w₀ θ₀ U', w x ≤ 1 := by
  apply valuation_le_one_of_mem_extendedSubalgebra_of_generators hw
  rintro y (rfl | rfl | rfl | ⟨j, rfl⟩)
  · exact h.valuation_root_le_one
  · exact h.valuation_updatedRoot_le_one
  · exact h.U1.le
  · exact h.valuation_updateCoord_le_one j

end TaylorHypotheses

end TaylorExpansion
end Desingularization.SemistableReduction.GoodCharts
