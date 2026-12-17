import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.CenterSubalgebra
open Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem valuation_pow_sub_pow_lt_one {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) (n : ℕ) :
    w (a ^ n - b ^ n) < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' ha) ih
    · rw [map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hb)) h

theorem valuation_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) {f g : ι → Ω}
    (hf : ∀ i ∈ s, w (f i) ≤ 1) (hg : ∀ i ∈ s, w (g i) ≤ 1) (hfg : ∀ i ∈ s, w (f i - g i) < 1) :
    w (∏ i ∈ s, f i - ∏ i ∈ s, g i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
        f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    rw [e]
    have hG : w (∏ i ∈ s, g i) ≤ 1 := by
      rw [map_prod]
      exact Finset.prod_le_one' fun i hi => hg i (Finset.mem_insert_of_mem hi)
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left' (hf a (Finset.mem_insert_self a s)))
        (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
          (fun i hi => hg i (Finset.mem_insert_of_mem hi))
          (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hG) (hfg a (Finset.mem_insert_self a s))

theorem valuation_aeval_sub_aeval_lt_one {S : Type*} [CommRing S] [Algebra S Ω] (hS : ∀ s : S, w (algebraMap S Ω s) ≤ 1) {m : ℕ}
    {W c : Fin m → Ω} (hW : ∀ i, w (W i) ≤ 1) (hc : ∀ i, w (c i) ≤ 1) (hWc : ∀ i, w (W i - c i) < 1)
    (P : MvPolynomial (Fin m) S) : w (MvPolynomial.aeval W P - MvPolynomial.aeval c P) < 1 := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    ← Finset.sum_sub_distrib]
  refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
  rw [← mul_sub, map_mul]
  refine lt_of_le_of_lt (mul_le_of_le_one_left' (hS _)) (valuation_prod_sub_prod_lt_one _ (fun i _ => ?_) (fun i _ => ?_)
    (fun i _ => valuation_pow_sub_pow_lt_one (hW i) (hc i) (hWc i) _))
  · rw [map_pow]
    exact pow_le_one₀ zero_le (hW i)
  · rw [map_pow]
    exact pow_le_one₀ zero_le (hc i)

theorem valuation_eval_sub_eval_lt_one {P Q : Polynomial Ω} (h : ∀ i, w (P.coeff i - Q.coeff i) < 1) {a : Ω} (ha : w a ≤ 1) :
    w (P.eval a - Q.eval a) < 1 := by
  rw [← eval_sub, eval_eq_sum_range]
  refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
  rw [map_mul, coeff_sub, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le ha)) (h i)

theorem valuation_le_one_of_valuation_sub_lt_one {x y : Ω} (hx : w x ≤ 1) (h : w (y - x) < 1) : w y ≤ 1 := by
  have := Valuation.map_add w (y - x) x
  rw [sub_add_cancel] at this
  exact this.trans (max_le h.le hx)

theorem valuation_eq_one_of_valuation_sub_lt_one {x y : Ω} (hx : w x = 1) (h : w (y - x) < 1) : w y = 1 := by
  rw [Valuation.map_eq_of_sub_lt w (by rwa [hx]), hx]

variable {k : Type u} [Field k] [Algebra k Ω]

theorem valuation_algebraMap_groundValuationRing_le_one (c : groundValuationRing k w) : w (algebraMap (groundValuationRing k w) Ω c) ≤ 1 := c.2

theorem residuesAlgebraicIndependent_of_valuation_sub_lt_one {s : ℕ} {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    (h : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k w W) : Desingularization.SemistableReduction.TerminalPresentations.ResiduesAlgebraicIndependent k w W1 := by
  intro P hP hP1
  have h1 := h P hP hP1
  have hW1 : ∀ l, w (W1 l) ≤ 1 := fun l => valuation_le_one_of_valuation_sub_lt_one (hW l) (hc l)
  have hk : ∀ c : k, (w.comap (algebraMap k Ω)) c ≤ 1 → w (algebraMap k Ω c) ≤ 1 := fun c hc => hc
  have hPo : ∀ d, w (algebraMap k Ω (P.coeff d)) ≤ 1 := fun d => hk _ (hP d)
  have key : w (MvPolynomial.aeval W1 P - MvPolynomial.aeval W P) < 1 := by
    classical
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
      ← Finset.sum_sub_distrib]
    refine Valuation.map_sum_lt _ one_ne_zero fun d _ => ?_
    rw [← mul_sub, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left' (hPo d)) (valuation_prod_sub_prod_lt_one _ (fun i _ => ?_) (fun i _ => ?_)
      (fun i _ => valuation_pow_sub_pow_lt_one (hW1 i) (hW i) (hc i) _))
    · rw [map_pow]
      exact pow_le_one₀ zero_le (hW1 i)
    · rw [map_pow]
      exact pow_le_one₀ zero_le (hW i)
  exact valuation_eq_one_of_valuation_sub_lt_one h1 key

theorem residueSeparableOver_of_valuation_sub_lt_one {s : ℕ} {W W1 : Fin s → Ω} (hW : ∀ l, w (W l) ≤ 1) (hc : ∀ l, w (W1 l - W l) < 1)
    {R R' : Subalgebra (groundValuationRing k w) Ω} (hRR : R ≤ R') (hR' : ∀ f ∈ R', w f ≤ 1)
    (h : ResidueSeparableOver w R' W) : ResidueSeparableOver w R W1 := by
  intro f hf
  obtain ⟨G, hG1, hG2⟩ := h f (hRR hf)
  have hW1 : ∀ l, w (W1 l) ≤ 1 := fun l => valuation_le_one_of_valuation_sub_lt_one (hW l) (hc l)
  have hf1 : w f ≤ 1 := hR' f (hRR hf)
  have hcoef : ∀ i, w ((G.map (MvPolynomial.aeval W1).toRingHom).coeff i -
      (G.map (MvPolynomial.aeval W).toRingHom).coeff i) < 1 := fun i => by
    rw [coeff_map, coeff_map]
    exact valuation_aeval_sub_aeval_lt_one valuation_algebraMap_groundValuationRing_le_one hW1 hW hc _
  have hdcoef : ∀ i, w ((derivative (G.map (MvPolynomial.aeval W1).toRingHom)).coeff i -
      (derivative (G.map (MvPolynomial.aeval W).toRingHom)).coeff i) < 1 := fun i => by
    rw [coeff_derivative, coeff_derivative, ← sub_mul, map_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_right' ?_) (hcoef (i + 1))
    have : ((↑i : Ω) + 1) = algebraMap (groundValuationRing k w) Ω ((i : groundValuationRing k w) + 1) := by simp
    rw [this]
    exact valuation_algebraMap_groundValuationRing_le_one _
  refine ⟨G, ?_, ?_⟩
  · have := valuation_eval_sub_eval_lt_one hcoef hf1
    exact lt_of_le_of_lt (by
      have e := Valuation.map_add w ((G.map (MvPolynomial.aeval W1).toRingHom).eval f -
        (G.map (MvPolynomial.aeval W).toRingHom).eval f) ((G.map (MvPolynomial.aeval W).toRingHom).eval f)
      rw [sub_add_cancel] at e
      exact e) (max_lt this hG1)
  · exact valuation_eq_one_of_valuation_sub_lt_one hG2 (valuation_eval_sub_eval_lt_one hdcoef hf1)

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ValuationApproximation
