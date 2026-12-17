import Foliation.Curves.Local.Uniformization.ValuedFieldEmbedding

universe u

namespace Foliation.Curves.Local.Derivations

open Classical in

noncomputable def negLogNormWithTop (Ω : Type u) [NormedField Ω] (x : Ω) : WithTop ℝ :=
  if x = 0 then ⊤ else ((-Real.log ‖x‖ : ℝ) : WithTop ℝ)

theorem negLogNormWithTop_of_ne {Ω : Type u} [NormedField Ω] {x : Ω} (hx : x ≠ 0) :
    negLogNormWithTop Ω x = ((-Real.log ‖x‖ : ℝ) : WithTop ℝ) := by
  unfold negLogNormWithTop; rw [if_neg hx]

theorem negLogNormWithTop_zero {Ω : Type u} [NormedField Ω] : negLogNormWithTop Ω 0 = ⊤ := by
  unfold negLogNormWithTop; rw [if_pos rfl]

theorem negLogNormWithTop_mul {Ω : Type u} [NormedField Ω] (x y : Ω) : negLogNormWithTop Ω (x * y) = negLogNormWithTop Ω x + negLogNormWithTop Ω y := by
  by_cases hx : x = 0
  · subst hx; rw [zero_mul, negLogNormWithTop_zero, WithTop.top_add]
  by_cases hy : y = 0
  · subst hy; rw [mul_zero, negLogNormWithTop_zero, WithTop.add_top]
  rw [negLogNormWithTop_of_ne (mul_ne_zero hx hy), negLogNormWithTop_of_ne hx, negLogNormWithTop_of_ne hy, ← WithTop.coe_add, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hx) (norm_ne_zero_iff.mpr hy), neg_add]

theorem min_le_negLogNormWithTop_add {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (x y : Ω) :
    min (negLogNormWithTop Ω x) (negLogNormWithTop Ω y) ≤ negLogNormWithTop Ω (x + y) := by
  by_cases hxy : x + y = 0
  · rw [hxy, negLogNormWithTop_zero]; exact le_top
  by_cases hx : x = 0
  · subst hx; simp
  by_cases hy : y = 0
  · subst hy; simp
  rw [negLogNormWithTop_of_ne hx, negLogNormWithTop_of_ne hy, negLogNormWithTop_of_ne hxy]
  have h1 := IsUltrametricDist.norm_add_le_max x y
  have hp : 0 < ‖x + y‖ := norm_pos_iff.mpr hxy
  rcases le_total ‖x‖ ‖y‖ with h | h
  · rw [max_eq_right h] at h1
    have := Real.log_le_log hp h1
    exact min_le_of_right_le (WithTop.coe_le_coe.mpr (by linarith))
  · rw [max_eq_left h] at h1
    have := Real.log_le_log hp h1
    exact min_le_of_left_le (WithTop.coe_le_coe.mpr (by linarith))

theorem negLogNormIsAddValuation : Uniformization.NegLogNormIsAddValuation.{u} := by
  intro Ω _ _
  refine ⟨AddValuation.of (negLogNormWithTop Ω) negLogNormWithTop_zero ?_ min_le_negLogNormWithTop_add negLogNormWithTop_mul, fun x => ⟨?_, ?_⟩⟩
  · rw [negLogNormWithTop_of_ne one_ne_zero, norm_one, Real.log_one, neg_zero]; rfl
  · rintro rfl; rw [AddValuation.of_apply, negLogNormWithTop_zero]
  · intro hx; rw [AddValuation.of_apply, negLogNormWithTop_of_ne hx]

end Foliation.Curves.Local.Derivations
