import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.SupNormOfEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesInverse
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {σ τ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma coeff_prod_pow_le (a : σ → MvPowerSeries τ E) (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1)
    (d : σ →₀ ℕ) (e : τ →₀ ℕ) : ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ 1 := by
  classical
  have key : ∀ (F : Finset σ) (f : σ → MvPowerSeries τ E), (∀ s I, ‖coeff I (f s)‖ ≤ 1) →
      ∀ e, ‖coeff e (∏ s ∈ F, f s)‖ ≤ 1 := by
    intro F f hf
    induction F using Finset.induction_on with
    | empty => intro e; rw [Finset.prod_empty, coeff_one]; split_ifs <;> simp
    | insert x F hx ih =>
      intro e; rw [Finset.prod_insert hx]
      simpa using SeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one (hf x) ih e
  have hpow : ∀ s (n : ℕ) I, ‖coeff I (a s ^ n)‖ ≤ 1 := by
    intro s n
    induction n with
    | zero => intro I; rw [pow_zero, coeff_one]; split_ifs <;> simp
    | succ n ih =>
      intro I; rw [pow_succ]
      simpa using SeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one ih (ha s) I
  exact key d.support (fun s => a s ^ d s) (fun s => hpow s (d s)) e

lemma coeff_subst_le [Finite σ] {a : σ → MvPowerSeries τ E} (h0 : ∀ s, constantCoeff (a s) = 0)
    (ha : ∀ s I, ‖coeff I (a s)‖ ≤ 1) {f : MvPowerSeries σ E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ I, ‖coeff I f‖ ≤ C) (e : τ →₀ ℕ) : ‖coeff e (subst a f)‖ ≤ C := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f e)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun d _ => ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d f‖ * ‖coeff e (d.prod fun s n => a s ^ n)‖ ≤ C * 1 :=
        mul_le_mul (hf d) (coeff_prod_pow_le a ha d e) (norm_nonneg _) hC
    _ = C := mul_one C

lemma constantCoeff_subst_of_eq_zero [Finite σ] {a : σ → MvPowerSeries τ E}
    (h0 : ∀ s, constantCoeff (a s) = 0) (f : MvPowerSeries σ E) :
    constantCoeff (subst a f) = constantCoeff f := by
  classical
  have hs := hasSubst_of_constantCoeff_zero (S := E) h0
  rw [constantCoeff_subst hs, finsum_eq_single _ 0]
  · simp
  · intro d hd
    obtain ⟨i, hi⟩ : ∃ i : σ, d i ≠ 0 := by
      by_contra! hc
      exact hd (Finsupp.ext hc)
    have hz : constantCoeff (d.prod fun s e ↦ a s ^ e) = 0 := by
      rw [map_finsuppProd]
      exact Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hi) (by simp [h0, zero_pow hi])
    rw [hz, smul_zero]

end
end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.SeriesInverse
