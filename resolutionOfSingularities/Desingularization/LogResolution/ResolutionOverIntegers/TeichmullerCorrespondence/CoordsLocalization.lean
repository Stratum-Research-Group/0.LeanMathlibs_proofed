import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift

section
variable {Kf : Type*} [Field Kf] {v : AbsoluteValue Kf ℝ}

theorem eq_one_of_sub_lt_one (hna : IsNonarchimedean v) {x y : Kf} (hy : v y = 1) (hxy : v (x - y) < 1) : v x = 1 := by
  have : x = y + (x - y) := by ring
  rw [this, norm_add_eq_left_of_lt hna (by rw [hy]; exact hxy), hy]

theorem lt_one_iff_of_sub_lt_one (hna : IsNonarchimedean v) {x y : Kf} (hx : v x ≤ 1) (hy : v y ≤ 1) (hxy : v (x - y) < 1) :
    v x < 1 ↔ v y < 1 := by
  constructor
  · intro h
    by_contra h'
    have hy1 : v y = 1 := le_antisymm hy (not_lt.mp h')
    exact absurd (eq_one_of_sub_lt_one hna hy1 hxy) (ne_of_lt h)
  · intro h
    by_contra h'
    have hx1 : v x = 1 := le_antisymm hx (not_lt.mp h')
    have hyx : v (y - x) < 1 := by rw [← AbsoluteValue.map_neg, neg_sub]; exact hxy
    exact absurd (eq_one_of_sub_lt_one hna hx1 hyx) (ne_of_lt h)

theorem div_sub_div_lt_one_of_isNonarchimedean (hna : IsNonarchimedean v) {b c b' c' : Kf} (hb : v b ≤ 1) (hc : v c = 1) (hc' : v c' = 1)
    (hbb : v (b' - b) < 1) (hcc : v (c' - c) < 1) : v (b' / c' - b / c) < 1 := by
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc; exact zero_ne_one hc
  have hc0' : c' ≠ 0 := fun h => by rw [h, map_zero] at hc'; exact zero_ne_one hc'
  have e : b' / c' - b / c = ((b' - b) * c - b * (c' - c)) / (c' * c) := by field_simp; ring
  rw [e, map_div₀, map_mul, hc, hc', mul_one, div_one]
  calc v ((b' - b) * c - b * (c' - c)) ≤ max (v ((b' - b) * c)) (v (-(b * (c' - c)))) := by
        rw [sub_eq_add_neg]; exact hna _ _
    _ < 1 := by
        rw [AbsoluteValue.map_neg, map_mul, map_mul, hc, mul_one]
        refine max_lt hbb ?_
        calc v b * v (c' - c) ≤ 1 * v (c' - c) := by gcongr
          _ < 1 := by rw [one_mul]; exact hcc
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct
