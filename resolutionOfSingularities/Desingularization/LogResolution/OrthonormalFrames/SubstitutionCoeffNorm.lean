import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.InverseSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {σ τ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_coeff_prod_pow_le_one (a : σ → MvPowerSeries τ E) (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    (d : σ →₀ ℕ) (e : τ →₀ ℕ) : ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ 1 := by
  classical
  have mulle : ∀ (f g : MvPowerSeries τ E), (∀ I, ‖coeff I f‖ ≤ 1) →
      (∀ I, ‖coeff I g‖ ≤ 1) → ∀ e, ‖coeff e (f * g)‖ ≤ 1 := by
    intro f g hf hg e
    rw [coeff_mul]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun p _ => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)
  have one_le : ∀ I, ‖coeff I (1 : MvPowerSeries τ E)‖ ≤ 1 := by
    intro I
    rw [coeff_one]
    split_ifs <;> simp
  have key : ∀ (F : Finset σ) (f : σ → MvPowerSeries τ E), (∀ s I, ‖coeff I (f s)‖ ≤ 1) →
      ∀ e, ‖coeff e (∏ s ∈ F, f s)‖ ≤ 1 := by
    intro F f hf
    induction F using Finset.induction_on with
    | empty => intro e; rw [Finset.prod_empty]; exact one_le e
    | insert x F hx ih =>
      intro e; rw [Finset.prod_insert hx]
      exact mulle _ _ (hf x) ih e
  have hpow : ∀ s (n : ℕ) I, ‖coeff I (a s ^ n)‖ ≤ 1 := by
    intro s n
    induction n with
    | zero => intro I; rw [pow_zero]; exact one_le I
    | succ n ih =>
      intro I; rw [pow_succ]
      exact mulle _ _ ih (ha s) I
  exact key d.support (fun s => a s ^ d s) (fun s => hpow s (d s)) e

lemma norm_coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ E} (h0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1) {f : MvPowerSeries σ E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [coeff_subst hs]
  have hfin := coeff_subst_finite hs f e
  rw [finsum_eq_sum _ hfin]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ C * 1 :=
        mul_le_mul (hf d) (norm_coeff_prod_pow_le_one a ha d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma constantCoeff_subst_of_constantCoeff_eq_zero [Finite σ] {a : σ → MvPowerSeries τ E}
    (h0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ E) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by
      by_contra! hc; exact hd (Finsupp.ext hc)
    have : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [map_finsuppProd]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [h0, zero_pow hi])
    rw [this, smul_zero]

end
end Desingularization.LogResolution.DeckTransformations.InverseSeries
