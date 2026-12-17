import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.PolynomialOverChartRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section

open Polynomial Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} {C : ValuationChart w K} {θ : Ω} {G : Polynomial Ω}
  {F : Type u} [Field F] [Algebra k F] (v : Valuation F ℝ≥0) (P Q : C.R →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w] F)

theorem valuation_algebraMap_le_one (hP1 : ∀ f, v (P f) ≤ 1) (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) : v (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) F c) ≤ 1 := by
  rw [← P.commutes]; exact hP1 _

theorem valuation_apply_eq_one_of_valuation_eq_one (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (hf : w (f : Ω) = 1) : v (P f) = 1 := by
  have hi := C.inv_mem_of_valuation_eq_one f.2 hf
  have h0 : (f : Ω) ≠ 0 := by intro h0; rw [h0] at hf; simp at hf
  have e : f * ⟨_, hi⟩ = 1 := Subtype.ext (mul_inv_cancel₀ h0)
  have e2 : v (P f) * v (P ⟨_, hi⟩) = 1 := by rw [← map_mul, ← map_mul, e, map_one, map_one]
  refine le_antisymm (hP1 f) ?_
  calc (1 : ℝ≥0) = v (P f) * v (P ⟨_, hi⟩) := e2.symm
    _ ≤ v (P f) * 1 := mul_le_mul' le_rfl (hP1 _)
    _ = v (P f) := mul_one _

theorem valuation_le_one_of_sub_le_one (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (h : v (Q f - P f) ≤ 1) : v (Q f) ≤ 1 := by
  have e : Q f = P f + (Q f - P f) := by ring
  rw [e]; exact (v.map_add _ _).trans (max_le (hP1 f) h)

theorem valuation_eq_one_of_sub_lt_one (hP1 : ∀ f, v (P f) ≤ 1) (f : C.R) (hf : w (f : Ω) = 1)
    (h : v (Q f - P f) < 1) : v (Q f) = 1 := by
  have e : Q f = P f + (Q f - P f) := by ring
  have hu := valuation_apply_eq_one_of_valuation_eq_one v P hP1 f hf
  rw [e, v.map_add_eq_of_lt_left (by rw [hu]; exact h), hu]

theorem valuation_sub_le_of_mul_eq (hP1 : ∀ f, v (P f) ≤ 1) {f g h : C.R} (e : f * h = g) (h1 : w (h : Ω) = 1) (ε : ℝ≥0)
    (hg : v (Q g - P g) ≤ ε) (hh : v (Q h - P h) ≤ ε) (hh' : v (Q h - P h) < 1) :
    v (Q f - P f) ≤ ε := by
  have eQ : Q f * Q h = Q g := by rw [← map_mul, e]
  have eP : P f * P h = P g := by rw [← map_mul, e]
  have hP := valuation_apply_eq_one_of_valuation_eq_one v P hP1 h h1
  have hQ := valuation_eq_one_of_sub_lt_one v P Q hP1 h h1 hh'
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

theorem valuation_sub_thetaInChartRing_le (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1) (hQP : ∀ f, v (Q f - P f) < 1)
    (ε : ℝ≥0) (ht : ∀ i, v (Q (coordInChartRing C i) - P (coordInChartRing C i)) ≤ ε) (hx0 : v (Q (boundaryProductInChartRing C) - P (boundaryProductInChartRing C)) ≤ ε) :
    v (Q (thetaInChartRing h) - P (thetaInChartRing h)) ≤ ε := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hQ1 : ∀ f, v (Q f) ≤ 1 := fun f => valuation_le_one_of_sub_le_one v P Q hP1 f (hQP f).le
  have hc : ∀ i, v (Q ((polyOverChartRing h).coeff i) - P ((polyOverChartRing h).coeff i)) ≤ ε := fun i =>
    (valuation_sub_le_of_mem_adjoin v Q P hk ε (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C))) (by
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact ⟨hQ1 _, hP1 _, hx0⟩
      · exact ⟨hQ1 _, hP1 _, ht j⟩) _ (polyOverChartRing_coeff_mem_adjoin h i)).2.2
  have hGQ : ((polyOverChartRing h).map (Q : C.R →+* F)).eval (Q (thetaInChartRing h)) = 0 := by
    have := ringHom_eval_eq_eval_map (Q : C.R →+* F) (polyOverChartRing h) (thetaInChartRing h)
    rw [polyOverChartRing_eval_thetaInChartRing_eq_zero h, map_zero] at this; exact this.symm
  have hGP : ((polyOverChartRing h).map (P : C.R →+* F)).eval (P (thetaInChartRing h)) = 0 := by
    have := ringHom_eval_eq_eval_map (P : C.R →+* F) (polyOverChartRing h) (thetaInChartRing h)
    rw [polyOverChartRing_eval_thetaInChartRing_eq_zero h, map_zero] at this; exact this.symm
  have h1 := valuation_eval_map_sub_le v (polyOverChartRing h) (Q : C.R →+* F) (P : C.R →+* F) ε hc (hQ1 (thetaInChartRing h))
  have h2 := valuation_eval_sub_eq v (p := (polyOverChartRing h).map (P : C.R →+* F)) (fun i => by rw [coeff_map]; exact hP1 _)
    (hQ1 (thetaInChartRing h)) (hP1 (thetaInChartRing h)) (by
      rw [derivative_map]
      have e := ringHom_eval_eq_eval_map (P : C.R →+* F) (derivative (polyOverChartRing h)) (thetaInChartRing h)
      have e' : ((derivative (polyOverChartRing h)).map (P : C.R →+* F)).eval (P (thetaInChartRing h)) =
          P ((derivative (polyOverChartRing h)).eval (thetaInChartRing h)) := e.symm
      rw [e']; exact valuation_apply_eq_one_of_valuation_eq_one v P hP1 _ (valuation_derivative_polyOverChartRing_eval_eq_one h)) (hQP _)
  rw [hGQ, zero_sub, v.map_neg] at h1
  rw [hGP, sub_zero] at h2
  rw [← h2]; exact h1

theorem valuation_sub_le_of_generators (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1) (hQP : ∀ f, v (Q f - P f) < 1)
    (ε : ℝ≥0) (ht : ∀ i, v (Q (coordInChartRing C i) - P (coordInChartRing C i)) ≤ ε) (hx0 : v (Q (boundaryProductInChartRing C) - P (boundaryProductInChartRing C)) ≤ ε) :
    ∀ f, v (Q f - P f) ≤ ε := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hQ1 : ∀ f, v (Q f) ≤ 1 := fun f => valuation_le_one_of_sub_le_one v P Q hP1 f (hQP f).le
  have hθ := valuation_sub_thetaInChartRing_le v P Q h hP1 hQP ε ht hx0
  have hS := valuation_sub_le_of_mem_adjoin v Q P hk ε (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact ⟨hQ1 _, hP1 _, hθ⟩
    · exact ⟨hQ1 _, hP1 _, hx0⟩
    · exact ⟨hQ1 _, hP1 _, ht j⟩)
  intro f
  obtain ⟨g, h', hg, hh, h1, e⟩ := exists_mul_eq_mem_adjoin_of_valuation_eq_one h f
  exact valuation_sub_le_of_mul_eq v P Q hP1 e h1 ε (hS g hg).2.2 (hS h' hh).2.2 (hQP h')

theorem valuation_sub_lt_one_of_generators (h : C.IsStandardEtalePresentation θ G) (hP1 : ∀ f, v (P f) ≤ 1)
    (ht : ∀ i, v (Q (coordInChartRing C i)) ≤ 1 ∧ v (Q (coordInChartRing C i) - P (coordInChartRing C i)) < 1)
    (hx0 : v (Q (boundaryProductInChartRing C)) ≤ 1 ∧ v (Q (boundaryProductInChartRing C) - P (boundaryProductInChartRing C)) < 1)
    (hθ : v (Q (thetaInChartRing h)) ≤ 1 ∧ v (Q (thetaInChartRing h) - P (thetaInChartRing h)) < 1) : ∀ f, v (Q f - P f) < 1 := by
  have hk := valuation_algebraMap_le_one v P hP1
  have hS := valuation_sub_lt_of_mem_adjoin v Q P hk 1 one_pos (insert (thetaInChartRing h) (insert (boundaryProductInChartRing C) (Set.range (coordInChartRing C)))) (by
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact ⟨hθ.1, hP1 _, hθ.2⟩
    · exact ⟨hx0.1, hP1 _, hx0.2⟩
    · exact ⟨(ht j).1, hP1 _, (ht j).2⟩)
  intro f
  obtain ⟨g, h', hg, hh, h1, e⟩ := exists_mul_eq_mem_adjoin_of_valuation_eq_one h f
  have hg' := (hS g hg).2.2
  have hh' := (hS h' hh).2.2
  exact lt_of_le_of_lt (valuation_sub_le_of_mul_eq v P Q hP1 e h1 (max (v (Q g - P g)) (v (Q h' - P h'))) (le_max_left _ _)
    (le_max_right _ _) hh') (max_lt hg' hh')

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.RootsNearChartPoints
