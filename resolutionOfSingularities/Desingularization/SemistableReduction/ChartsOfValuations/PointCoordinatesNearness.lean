import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesPolynomialInChart
open Polynomial Desingularization.SemistableReduction.LocalMonomialization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : MonomialChart w K} {θ : Ω} {G : (MvPolynomial C.CoordinateIndex k)[X]}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[k] F)

theorem valuation_algebraMap_le_one (hP1 : ∀ f, v (P f) ≤ 1) (c : k) : v (algebraMap k F c) ≤ 1 := by
  simpa using hP1 (algebraMap k C.R c)

theorem valuation_map_eq_one_of_eq_one (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (hf : w (f : Ω) = 1) : v (P f) = 1 := by
  have hi := C.inv_mem f.2 hf
  have h0 : (f : Ω) ≠ 0 := by intro h0; rw [h0] at hf; simp at hf
  have e : f * ⟨_, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have e2 : v (P f) * v (P ⟨_, hi⟩) = 1 := by rw [← map_mul, ← map_mul, e, map_one, map_one]
  refine le_antisymm (hP1 f) ?_
  calc (1 : ℝ≥0) = v (P f) * v (P ⟨_, hi⟩) := e2.symm
    _ ≤ v (P f) * 1 := mul_le_mul' le_rfl (hP1 _)
    _ = v (P f) := mul_one _

theorem valuation_le_one_of_near (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (h : v (Q f - P f) ≤ 1) : v (Q f) ≤ 1 := by
  have e : Q f = P f + (Q f - P f) := by ring
  rw [e]; exact (v.map_add _ _).trans (max_le (hP1 f) h)

theorem valuation_eq_one_of_near (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (hf : w (f : Ω) = 1)
    (h : v (Q f - P f) < 1) : v (Q f) = 1 := by
  have e : Q f = P f + (Q f - P f) := by ring
  have hu := valuation_map_eq_one_of_eq_one v P hP1 f hf
  rw [e, v.map_add_eq_of_lt_left (by rw [hu]; exact h), hu]

theorem sub_le_of_mul_eq_of_valuation_eq_one (hP1 : ∀ f, v (P f) ≤ 1) {f g h : C.R} (e : f * h = g) (h1 : w (h : Ω) = 1) (ε : ℝ≥0)
    (hg : v (Q g - P g) ≤ ε) (hh : v (Q h - P h) ≤ ε) (hh' : v (Q h - P h) < 1) :
    v (Q f - P f) ≤ ε := by
  have eQ : Q f * Q h = Q g := by rw [← map_mul, e]
  have eP : P f * P h = P g := by rw [← map_mul, e]
  have hP := valuation_map_eq_one_of_eq_one v P hP1 h h1
  have hQ := valuation_eq_one_of_near v P Q hP1 h h1 hh'
  have key : (Q f - P f) * (Q h * P h) = (Q g - P g) * P h - P g * (Q h - P h) := by
    linear_combination (P h) * eQ - (Q h) * eP
  have : v (Q f - P f) = v ((Q g - P g) * P h - P g * (Q h - P h)) := by
    rw [← key, map_mul, map_mul, hP, hQ, mul_one, mul_one]
  rw [this, sub_eq_add_neg]
  refine (v.map_add _ _).trans (max_le ?_ ?_)
  · rw [map_mul, hP, mul_one]; exact hg
  · rw [v.map_neg, map_mul]
    calc _ ≤ 1 * ε := mul_le_mul' (hP1 g) hh
      _ = ε := one_mul _

theorem thetaInChart_sub_le_of_coordsInChart_sub_le (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1) (hQP : ∀ f, v (Q f - P f) < 1)
    (ε : ℝ≥0) (ht : ∀ i, v (Q (coordsInChart C i) - P (coordsInChart C i)) ≤ ε) :
    v (Q (thetaInChart h) - P (thetaInChart h)) ≤ ε := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hQ1 : ∀ f, v (Q f) ≤ 1 := fun f => valuation_le_one_of_near v P Q hP1 f (hQP f).le
  have hc : ∀ i, v (Q ((polynomialInChart C G).coeff i) - P ((polynomialInChart C G).coeff i)) ≤ ε := fun i =>
    (forall_mem_adjoin_sub_le v Q P hk ε (Set.range (coordsInChart C)) (by
      rintro _ ⟨j, rfl⟩; exact ⟨hQ1 _, hP1 _, ht j⟩) _ (polynomialInChart_coeff_mem_adjoin i)).2.2
  have hGQ : ((polynomialInChart C G).map (Q : C.R →+* F)).eval (Q (thetaInChart h)) = 0 := by
    have := map_eval_eq_eval_map (Q : C.R →+* F) (polynomialInChart C G) (thetaInChart h)
    rw [polynomialInChart_eval_thetaInChart h, map_zero] at this; exact this.symm
  have hGP : ((polynomialInChart C G).map (P : C.R →+* F)).eval (P (thetaInChart h)) = 0 := by
    have := map_eval_eq_eval_map (P : C.R →+* F) (polynomialInChart C G) (thetaInChart h)
    rw [polynomialInChart_eval_thetaInChart h, map_zero] at this; exact this.symm
  have h1 := eval_map_sub_le v (polynomialInChart C G) (Q : C.R →+* F) (P : C.R →+* F) ε hc (hQ1 (thetaInChart h))
  have h2 := valuation_eval_sub_eq_of_derivative_eq_one v (p := (polynomialInChart C G).map (P : C.R →+* F)) (fun i => by rw [coeff_map]; exact hP1 _)
    (hQ1 (thetaInChart h)) (hP1 (thetaInChart h)) (by
      rw [derivative_map]
      have e := map_eval_eq_eval_map (P : C.R →+* F) (derivative (polynomialInChart C G)) (thetaInChart h)
      have e' : ((derivative (polynomialInChart C G)).map (P : C.R →+* F)).eval (P (thetaInChart h)) =
          P ((derivative (polynomialInChart C G)).eval (thetaInChart h)) := e.symm
      rw [e']; exact valuation_map_eq_one_of_eq_one v P hP1 _ (valuation_derivative_polynomialInChart_eval_eq_one h)) (hQP _)
  rw [hGQ, zero_sub, v.map_neg] at h1
  rw [hGP, sub_zero] at h2
  rw [← h2]; exact h1

theorem sub_le_of_coordsInChart_sub_le (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1) (hQP : ∀ f, v (Q f - P f) < 1)
    (ε : ℝ≥0) (ht : ∀ i, v (Q (coordsInChart C i) - P (coordsInChart C i)) ≤ ε) : ∀ f, v (Q f - P f) ≤ ε := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hQ1 : ∀ f, v (Q f) ≤ 1 := fun f => valuation_le_one_of_near v P Q hP1 f (hQP f).le
  have hθ := thetaInChart_sub_le_of_coordsInChart_sub_le v P Q h hP1 hQP ε ht
  have hS := forall_mem_adjoin_sub_le v Q P hk ε (insert (thetaInChart h) (Set.range (coordsInChart C))) (by
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨hQ1 _, hP1 _, hθ⟩
    · exact ⟨hQ1 _, hP1 _, ht j⟩)
  intro f
  obtain ⟨g, h', hg, hh, h1, e⟩ := exists_mul_eq_mem_adjoin_thetaInChart h f
  exact sub_le_of_mul_eq_of_valuation_eq_one v P Q hP1 e h1 ε (hS g hg).2.2 (hS h' hh).2.2 (hQP h')

theorem sub_lt_one_of_generators_near (h : C.IsStandardEtale θ G) (hP1 : ∀ f, v (P f) ≤ 1)
    (ht : ∀ i, v (Q (coordsInChart C i)) ≤ 1 ∧ v (Q (coordsInChart C i) - P (coordsInChart C i)) < 1)
    (hθ : v (Q (thetaInChart h)) ≤ 1 ∧ v (Q (thetaInChart h) - P (thetaInChart h)) < 1) : ∀ f, v (Q f - P f) < 1 := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hS := forall_mem_adjoin_sub_lt v Q P hk 1 one_pos (insert (thetaInChart h) (Set.range (coordsInChart C))) (by
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact ⟨hθ.1, hP1 _, hθ.2⟩
    · exact ⟨(ht j).1, hP1 _, (ht j).2⟩)
  intro f
  obtain ⟨g, h', hg, hh, h1, e⟩ := exists_mul_eq_mem_adjoin_thetaInChart h f
  have hg' := (hS g hg).2.2
  have hh' := (hS h' hh).2.2
  exact lt_of_le_of_lt (sub_le_of_mul_eq_of_valuation_eq_one v P Q hP1 e h1 (max (v (Q g - P g)) (v (Q h' - P h'))) (le_max_left _ _)
    (le_max_right _ _) hh') (max_lt hg' hh')

end Desingularization.SemistableReduction.Charts.ChartPolynomialRoot
