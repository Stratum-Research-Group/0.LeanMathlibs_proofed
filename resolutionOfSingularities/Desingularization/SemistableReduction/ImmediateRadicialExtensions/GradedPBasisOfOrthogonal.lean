import Desingularization.SemistableReduction.ImmediateRadicialExtensions.OrthogonalAppend
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions

open Desingularization.SemistableReduction.AlgClosedValuedFields.ImmediateExtensions

variable {p : ℕ} [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0}

theorem isGradedPBasis_of_isOrthogonal_of_approx {s n : ℕ} (hsn : s ≤ n) (t₀ : Fin s → K) (τ : Fin n → K)
    (hτ : ∀ (i : Fin n) (h : (i : ℕ) < s), τ i = t₀ ⟨i, h⟩)
    (hO : IsOrthogonal v (frobeniusImage p (⊤ : Subfield K)) (fun I : Fin s → Fin p => basisMonomial t₀ I))
    (hA : ∀ g : K, g ≠ 0 → ∃ A : (Fin s → Fin p) → K, v (g - ∑ I, basisMonomial t₀ I * A I ^ p) < v g) :
    Desingularization.NonarchimedeanAnalysis.IsGradedPBasis v p τ s := by
  let e : Desingularization.NonarchimedeanAnalysis.FinBelow n s ≃ Fin s :=
    { toFun := fun m => ⟨m.1, m.2⟩, invFun := fun i => ⟨⟨i, lt_of_lt_of_le i.2 hsn⟩, i.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let E : (Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p) ≃ (Fin s → Fin p) := e.arrowCongr (Equiv.refl _)
  have hmon : ∀ J : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p, ∏ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, τ m.1 ^ (J m : ℕ) = basisMonomial t₀ (E J) := by
    intro J
    rw [basisMonomial]
    refine Fintype.prod_equiv e _ _ fun m => ?_
    rw [hτ m.1 m.2]
    simp [E, e, Equiv.arrowCongr]
  have key : ∀ f : (Fin s → Fin p) → K, ∑ I : Desingularization.NonarchimedeanAnalysis.FinBelow n s → Fin p, f (E I) = ∑ I, f I :=
    fun f => E.sum_comp f
  refine ⟨fun A J => ?_, fun m => ?_, fun g hg => ?_⟩
  · have h1 := hO.2 (fun I => A (E.symm I) ^ p) (fun I => pow_mem_frobeniusImage (S := ⊤) trivial) (E J)
    have h2 : ∑ I, (∏ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, τ m.1 ^ (I m : ℕ)) * A I ^ p =
        ∑ I, A (E.symm I) ^ p * basisMonomial t₀ I := by
      rw [← key]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [hmon, Equiv.symm_apply_apply, mul_comm]
    rw [h2, hmon, mul_comm]
    simpa using h1
  · rw [hτ m.1 m.2]; exact ne_zero_of_isOrthogonal_basisMonomial hO _
  · obtain ⟨A, hA⟩ := hA g hg
    refine ⟨fun J => A (E J), ?_⟩
    have h2 : ∑ I, (∏ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, τ m.1 ^ (I m : ℕ)) * A (E I) ^ p = ∑ I, basisMonomial t₀ I * A I ^ p := by
      rw [← key]
      exact Finset.sum_congr rfl fun I _ => by rw [hmon]
    rw [h2]; exact hA

end Desingularization.SemistableReduction.AlgClosedValuedFields.GradedExtensions
