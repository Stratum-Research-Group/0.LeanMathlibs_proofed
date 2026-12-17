import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GaussTupleTranslation
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
variable {k : Type u} {F : Type u} [Field k] [NormedField F] [IsUltrametricDist F] [Algebra k F] {N : ℕ}

theorem norm_eval₂_le_of_isGaussTuple {L : IntermediateField k F} {Q : L →ₐ[k] F} {b z : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) Q b ρ) (hz : ∀ i, ‖z i‖ ≤ ρ i) (p : MvPolynomial (Fin N) L) :
    ‖eval₂ (Q : L →+* F) z p‖ ≤ ‖eval₂ (Q : L →+* F) b p‖ := by
  rw [Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.eval₂_eq_sum_support Q z p]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun d _ => ?_
  refine le_trans ?_ ((norm_eq_and_le_of_isGaussTuple hG).2 p d)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => ?_
  rw [norm_pow, norm_pow, (norm_eq_and_le_of_isGaussTuple hG).1 i]
  exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _

theorem isGaussTuple_add_of_norm_le {L : IntermediateField k F} {b : Fin N → F} {ρ : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation F) L.val b ρ) (t : Fin N → L) (ht : ∀ i, ‖(t i : F)‖ ≤ ρ i) :
    IsGaussTuple (normValuation F) L.val (fun i => b i + t i) ρ := by
  have hb := (norm_eq_and_le_of_isGaussTuple hG).1
  have hq : ∀ (p : MvPolynomial (Fin N) L) (z : Fin N → F),
      eval₂ (L.val : L →+* F) z (bind₁ (fun i => X i + C (t i)) p) =
        eval₂ (L.val : L →+* F) (fun i => z i + t i) p := by
    intro p z
    have := eval₂Hom_bind₁ (L.val : L →+* F) z (fun i => X i + C (t i)) p
    simp only [coe_eval₂Hom] at this
    rw [this]
    congr 1
    funext i
    simp
  have key : ∀ p : MvPolynomial (Fin N) L,
      ‖eval₂ (L.val : L →+* F) b p‖ ≤ ‖eval₂ (L.val : L →+* F) (fun i => b i + t i) p‖ := by
    intro p
    have h1 : eval₂ (L.val : L →+* F) b p =
        eval₂ (L.val : L →+* F) (fun i => b i - t i) (bind₁ (fun i => X i + C (t i)) p) := by
      rw [hq]; simp
    rw [h1, ← hq]
    refine norm_eval₂_le_of_isGaussTuple hG (fun i => ?_) _
    refine (norm_sub_le_max _ _).trans (max_le ?_ (ht i))
    rw [hb i]
  have hn : ∀ i, ‖b i + t i‖ = ρ i := by
    intro i
    refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hb i).le (ht i))) ?_
    have := key (X i)
    simp only [eval₂_X] at this
    rw [← hb i]; exact this
  refine isGaussTuple_of_norm hn fun p d => ?_
  have e : ‖∏ i, (b i + t i) ^ d i‖ = ‖∏ i, b i ^ d i‖ := by
    simp only [norm_prod, norm_pow, hn, hb]
  rw [e]
  exact ((norm_eq_and_le_of_isGaussTuple hG).2 p d).trans (key p)

end Desingularization.LogResolution.PushedBall.GaussTupleTranslation
