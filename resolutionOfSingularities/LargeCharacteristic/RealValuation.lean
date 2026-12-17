import Mathlib

noncomputable section

namespace LargeCharacteristic

abbrev RealValuation (R : Type*) [Ring R] :=
  AddValuation R (WithTop ℝ)

variable {R : Type*} [Ring R] (v : RealValuation R)

theorem RealValuation.apply_mul (x y : R) : v (x * y) = v x + v y :=
  v.map_mul x y

theorem RealValuation.min_le_apply_add (x y : R) : min (v x) (v y) ≤ v (x + y) :=
  v.map_add x y

theorem RealValuation.apply_zero : v 0 = ⊤ :=
  v.map_zero

theorem RealValuation.apply_one : v 1 = 0 :=
  v.map_one

def trivialRealValuation (K : Type*) [Field K] : RealValuation K := by
  classical
  exact AddValuation.of (fun x => if x = 0 then ⊤ else 0) (by simp) (by simp)
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · simp only [hx, hy, if_false, min_self]
          split_ifs <;> simp)
    (fun x y => by
      by_cases hx : x = 0
      · simp [hx]
      · by_cases hy : y = 0
        · simp [hy]
        · simp [hx, hy])

theorem trivialRealValuation_apply_of_ne_zero {K : Type*} [Field K] {x : K} (hx : x ≠ 0) :
    trivialRealValuation K x = 0 := by
  simp [trivialRealValuation, AddValuation.of_apply, hx]

end LargeCharacteristic

end
