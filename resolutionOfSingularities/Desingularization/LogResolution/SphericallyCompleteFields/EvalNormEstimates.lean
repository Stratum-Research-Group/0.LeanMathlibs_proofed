import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.OrthonormalPBasis.CompleteWoundSetting
import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCoeffBounds
import Desingularization.LogResolution.IsometricExtensions.NormResidueField
import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation
import Desingularization.CompleteValuedFields.TruncBoxSeries
import Desingularization.CompleteValuedFields.EvalTsum

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_prod_sub_prod_le {ι : Type*} (T : Finset ι) (a b : ι → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖∏ i ∈ T, a i - ∏ i ∈ T, b i‖ ≤ δ ∧ ‖∏ i ∈ T, a i‖ ≤ 1 ∧ ‖∏ i ∈ T, b i‖ ≤ 1 := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hδ]
  | insert x T hx ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    refine ⟨?_, ?_, ?_⟩
    · have : a x * ∏ i ∈ T, a i - b x * ∏ i ∈ T, b i =
          a x * (∏ i ∈ T, a i - ∏ i ∈ T, b i) + (a x - b x) * ∏ i ∈ T, b i := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [norm_mul]; nlinarith [norm_nonneg (a x), norm_nonneg (∏ i ∈ T, a i - ∏ i ∈ T, b i), ha x]
      · rw [norm_mul]; nlinarith [norm_nonneg (a x - b x), norm_nonneg (∏ i ∈ T, b i), hab x]
    · rw [norm_mul]; nlinarith [norm_nonneg (a x), norm_nonneg (∏ i ∈ T, a i), ha x]
    · rw [norm_mul]; nlinarith [norm_nonneg (b x), norm_nonneg (∏ i ∈ T, b i), hb x]

lemma norm_pow_sub_pow_le {x y : P} {δ : ℝ} (hδ : 0 ≤ δ) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hxy : ‖x - y‖ ≤ δ)
    (e : ℕ) : ‖x ^ e - y ^ e‖ ≤ δ ∧ ‖x ^ e‖ ≤ 1 ∧ ‖y ^ e‖ ≤ 1 := by
  have := norm_prod_sub_prod_le (Finset.range e) (fun _ => x) (fun _ => y) hδ (fun _ => hx) (fun _ => hy)
    (fun _ => hxy)
  simpa [Finset.prod_const] using this

lemma norm_finsuppProd_pow_sub_le {σ : Type*} (I : σ →₀ ℕ) (a b : σ → P) {δ : ℝ} (hδ : 0 ≤ δ)
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (hab : ∀ i, ‖a i - b i‖ ≤ δ) :
    ‖(I.prod fun s e => a s ^ e) - I.prod fun s e => b s ^ e‖ ≤ δ ∧
      ‖I.prod fun s e => a s ^ e‖ ≤ 1 ∧ ‖I.prod fun s e => b s ^ e‖ ≤ 1 :=
  norm_prod_sub_prod_le I.support (fun s => a s ^ I s) (fun s => b s ^ I s) hδ
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).2.1)
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).2.2)
    (fun s => (norm_pow_sub_pow_le hδ (ha s) (hb s) (hab s) _).1)

end

end Desingularization.LogResolution.AdditivePolynomials.IntegralSeriesReduction
