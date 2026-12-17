import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel
namespace UltrametricPolynomialNorm
variable {k Ω : Type*} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_pow_sub_pow_le {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (n : ℕ) :
    ‖x ^ n - y ^ n‖ ≤ ‖x - y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x ^ n * (x - y) + (x ^ n - y ^ n) * y := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
    · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hy).trans ih

theorem norm_eq_of_norm_sub_lt {u u' : Ω} (h : ‖u' - u‖ < ‖u‖) : ‖u'‖ = ‖u‖ := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (u' - u) u
    rw [sub_add_cancel] at this; exact this.trans (max_le h.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max u' (-(u' - u))
    rw [show u' + -(u' - u) = u by ring, norm_neg] at this
    rcases le_total ‖u'‖ ‖u' - u‖ with hle | hle
    · rw [max_eq_right hle] at this; exact absurd (this.trans_lt h) (lt_irrefl _)
    · rwa [max_eq_left hle] at this

theorem norm_div_sub_div_lt_one {b u b' u' : Ω} (hbu : ‖b‖ = ‖u‖) (hu : u ≠ 0) (hb' : ‖b' - b‖ < ‖b‖)
    (hu' : ‖u' - u‖ < ‖u‖) : ‖b' / u' - b / u‖ < 1 := by
  have hn := norm_eq_of_norm_sub_lt hu'
  have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hu0 : u' ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact hpos.ne hn
  have e : b' / u' - b / u = ((b' - b) * u - b * (u' - u)) / (u' * u) := by field_simp; ring
  rw [e, norm_div, norm_mul, hn, div_lt_one (by positivity)]
  rw [sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
  · rw [norm_mul, ← hbu]; exact mul_lt_mul_of_pos_right hb' (hbu ▸ hpos)
  · rw [norm_neg, norm_mul, hbu]; exact mul_lt_mul_of_pos_left hu' hpos

end UltrametricPolynomialNorm
end Desingularization.SemistableReduction.TerminalPresentations.FiniteLevel
