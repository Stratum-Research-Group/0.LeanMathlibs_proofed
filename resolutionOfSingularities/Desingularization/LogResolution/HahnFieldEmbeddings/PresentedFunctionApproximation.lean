import Desingularization.HenselianFunctions.OverconvergentEvaluation
import Desingularization.LogResolution.StableChartRefinement.ApproximationOnFiber
import Desingularization.LogResolution.AdjoinedVariables.OpenUnitBallIdeal
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.HenselLifting Desingularization.HenselianFunctions.Overconvergence

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

theorem norm_eq_of_norm_sub_lt {a b : F} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖b - a‖ := by
    have := IsUltrametricDist.norm_add_le_max a (b - a)
    rwa [add_sub_cancel] at this
  have h2 : ‖a‖ ≤ max ‖b‖ ‖a - b‖ := by
    have := IsUltrametricDist.norm_add_le_max b (a - b)
    rwa [add_sub_cancel] at this
  rw [norm_sub_rev] at h1
  refine le_antisymm (h1.trans (max_le le_rfl h.le)) ?_
  rcases le_max_iff.1 h2 with h3 | h3
  · exact h3
  · exact absurd h3 (not_le.2 h)

theorem norm_evalPoint_lt_of_norm_coeff_lt {R : Type u} [CommRing R] {e : ℕ} (P : R →+* F) (s : Fin e → F) (hs : ∀ i, ‖s i‖ ≤ 1)
    (p : MvPolynomial (Fin e) R) {θ : ℝ} (hθ : 0 < θ) (h : ∀ d, ‖P (p.coeff d)‖ < θ) : ‖Desingularization.HenselianFunctions.evalPoint P s p‖ < θ := by
  classical
  rw [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_eq]
  rcases p.support.eq_empty_or_nonempty with he | hne
  · rw [he, Finset.sum_empty, norm_zero]
    exact hθ
  obtain ⟨d, -, hd⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun d => P (p.coeff d) * ∏ i ∈ d.support, s i ^ d i)
  refine hd.trans_lt ?_
  rw [norm_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h d)
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (hs i)
end

variable {K : Type u} [Field K] {γg : Subfield K} (v : Valuation K ℝ≥0)
  {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_mvPolynomial_approx_of_isPresentedFunction (hγ : IsGround (groundIn γg v.integer)) {e : ℕ} (P : K →+* F) (hP : ∀ r, ‖P r‖₊ = v r) (P₀ : v.integer →+* F) (hP₀ : P₀ = P.comp v.integer.subtype)
    (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀)
    (f : (MvPolynomial (Fin e) v.integer →+* F) → F) (hf : IsPresentedFunction (PushedBall.groundPolynomial γg v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) f)
    (h0 : f (Desingularization.HenselianFunctions.evalPoint P₀ s₀) ≠ 0) :
    ∃ q : MvPolynomial (Fin e) v.integer, (∃ d₀, ‖P₀ (q.coeff d₀)‖ = ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      (∀ d, ‖P₀ (q.coeff d)‖ ≤ ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
  set θ := ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ with hθdef
  have hθ : 0 < θ := norm_pos_iff.2 h0
  obtain ⟨q, hq⟩ := GroundSubfield.exists_mvPolynomial_approx_on_fiber hγ hf P hP (half_pos hθ)
  rw [← hP₀] at hq
  have happ : ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < θ := fun s hs =>
    (hq s hs).trans_lt (half_lt_self hθ)
  have hq0 : ‖Desingularization.HenselianFunctions.evalPoint P₀ s₀ q‖ = θ := norm_eq_of_norm_sub_lt (happ s₀ hs₀.1)
  have hle : ∀ d, ‖P₀ (q.coeff d)‖ ≤ θ := fun d => hq0 ▸ hs₀.2 q d
  refine ⟨q, ?_, hle, happ⟩
  by_contra hno
  push Not at hno
  have := norm_evalPoint_lt_of_norm_coeff_lt P₀ s₀ hs₀.1 q hθ fun d => lt_of_le_of_ne (hle d) (hno d)
  rw [hq0] at this
  exact lt_irrefl _ this

theorem exists_polynomial_point_norm_isPresentedFunction_eq (hγ : IsGround (groundIn γg v.integer)) {k : Type u} [Field k] [Algebra k F] {ω : F}
    (hω : ∀ g : Polynomial k, g ≠ 0 → ‖Polynomial.aeval ω g‖ = 1) {e : ℕ} (P : K →+* F) (hP : ∀ r, ‖P r‖₊ = v r) (P₀ : v.integer →+* F)
    (hP₀ : P₀ = P.comp v.integer.subtype) (s₀ : Fin e → F) (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint P₀ s₀)
    {ι : Type*} (S : Finset ι) (f : ι → (MvPolynomial (Fin e) v.integer →+* F) → F)
    (hf : ∀ j ∈ S, IsPresentedFunction (PushedBall.groundPolynomial γg v.integer e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e) (f j)) (h0 : ∀ j ∈ S, f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀) ≠ 0) :
    ∃ c : Fin e → Polynomial k, ∀ j ∈ S, ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ fun i => Polynomial.aeval ω (c i))‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
  classical
  have hex : ∀ j, j ∈ S → ∃ q : MvPolynomial (Fin e) v.integer, (∃ d₀, ‖P₀ (q.coeff d₀)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      (∀ d, ‖P₀ (q.coeff d)‖ ≤ ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖) ∧
      ∀ s : Fin e → F, (∀ i, ‖s i‖ ≤ 1) → ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s) - Desingularization.HenselianFunctions.evalPoint P₀ s q‖ < ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ :=
    fun j hj => exists_mvPolynomial_approx_of_isPresentedFunction v hγ P hP P₀ hP₀ s₀ hs₀ (f j) (hf j hj) (h0 j hj)
  choose! q hq1 hq2 hq3 using hex
  have hex2 : ∀ j, j ∈ S → ∃ d₀, ‖P₀ ((q j).coeff d₀)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := hq1
  choose! d₀ hd₀ using hex2
  let γ : ι → F := fun j => (P₀ ((q j).coeff (d₀ j)))⁻¹
  let qh : ι → MvPolynomial (Fin e) F := fun j => C (γ j) * map P₀ (q j)
  have hθ : ∀ j ∈ S, 0 < ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := fun j hj => norm_pos_iff.2 (h0 j hj)
  have hγ' : ∀ j ∈ S, ‖γ j‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖⁻¹ := fun j hj => by
    simp only [γ, norm_inv, hd₀ j hj]
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.AdditiveActions.GaussTupleNorms.exists_polynomial_norm_eval_eq_one hω S qh
    (fun j hj d => by
      simp only [qh, coeff_C_mul, coeff_map, norm_mul, hγ' j hj]
      rw [inv_mul_le_iff₀ (hθ j hj), mul_one]
      exact hq2 j hj d)
    (fun j hj => ⟨d₀ j, by
      simp only [qh, coeff_C_mul, coeff_map, norm_mul, hγ' j hj, hd₀ j hj]
      exact inv_mul_cancel₀ (hθ j hj).ne'⟩)
  refine ⟨c, fun j hj => ?_⟩
  have hs1 : ∀ i, ‖Polynomial.aeval ω (c i)‖ ≤ 1 := fun i => by
    by_cases h : c i = 0
    · simp [h]
    · exact (hω _ h).le
  have hv : ‖Desingularization.HenselianFunctions.evalPoint P₀ (fun i => Polynomial.aeval ω (c i)) (q j)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
    have := hc j hj
    simp only [qh, map_mul, eval_C, eval_map, norm_mul, hγ' j hj] at this
    have h2 : ‖eval₂ P₀ (fun i => Polynomial.aeval ω (c i)) (q j)‖ = ‖f j (Desingularization.HenselianFunctions.evalPoint P₀ s₀)‖ := by
      rw [inv_mul_eq_one₀ (hθ j hj).ne'] at this
      exact this.symm
    exact h2
  have h3 := hq3 j hj _ hs1
  rw [← hv] at h3
  rw [norm_eq_of_norm_sub_lt (a := Desingularization.HenselianFunctions.evalPoint P₀ (fun i => Polynomial.aeval ω (c i)) (q j)) (by rwa [norm_sub_rev]), hv]

end Desingularization.LogResolution.AdditiveWords.ScaledPointMaps
