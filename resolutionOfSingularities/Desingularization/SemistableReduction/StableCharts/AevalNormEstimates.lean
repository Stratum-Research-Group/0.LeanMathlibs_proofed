import Desingularization.SemistableReduction.StableCharts.DominantTermNearness
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_algebraMap_le_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · have h1 := hw c hc
    have h2 : ‖algebraMap k Ω c‖₊ = 1 := h1
    rw [← coe_nnnorm, h2]
    simp

theorem norm_aeval_sub_aeval_lt_one (hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω)) {m : ℕ} {x x' : Fin m → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ < 1) (P : MvPolynomial (Fin m) k) :
    ‖aeval x P‖ ≤ 1 ∧ ‖aeval x' P‖ ≤ 1 ∧ ‖aeval x P - aeval x' P‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, sub_self, norm_zero]
    exact ⟨norm_algebraMap_le_one hw c, norm_algebraMap_le_one hw c, zero_lt_one⟩
  | add P Q hP hQ =>
    simp only [map_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.1 hQ.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.1 hQ.2.1), ?_⟩
    rw [show aeval x P + aeval x Q - (aeval x' P + aeval x' Q) =
      (aeval x P - aeval x' P) + (aeval x Q - aeval x' Q) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [map_mul, aeval_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hP.1 (norm_nonneg _) (hx i),
      by rw [norm_mul]; exact mul_le_one₀ hP.2.1 (norm_nonneg _) (hx' i), ?_⟩
    rw [show aeval x P * x i - aeval x' P * x' i =
      (aeval x P - aeval x' P) * x i + aeval x' P * (x i - x' i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖aeval x P - aeval x' P‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hP.2.2
    · rw [norm_mul]
      calc _ ≤ 1 * ‖x i - x' i‖ := mul_le_mul_of_nonneg_right hP.2.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hxx i

theorem aeval_fin_cons {s : ℕ} (z : Ω) (W : Fin s → Ω) (P : MvPolynomial (Fin (s + 1)) k) :
    aeval (Fin.cons z W : Fin (s + 1) → Ω) P =
      Polynomial.eval₂ ((aeval W : MvPolynomial (Fin s) k →ₐ[k] Ω) : MvPolynomial (Fin s) k →+* Ω) z
        (finSuccEquiv k s P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← algebraMap_eq, AlgEquiv.commutes]
    simp [Polynomial.algebraMap_apply]
  | add P Q hP hQ => rw [map_add, map_add, Polynomial.eval₂_add, hP, hQ]
  | mul_X P i hP =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hP, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => simp [finSuccEquiv_X_zero]
    | succ j => simp [finSuccEquiv_X_succ]

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
