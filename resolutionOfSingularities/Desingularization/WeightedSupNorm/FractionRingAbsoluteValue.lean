import Desingularization.WeightedSupNorm.GaussNormMultiplicative

universe u
namespace Desingularization.PowerSeriesHomomorphisms.GaussNormExtension

section
variable {T : Type u} [CommRing T] [IsDomain T] (g : T → NNReal)

noncomputable def fractionRingValue (x : FractionRing T) : NNReal :=
  g (IsLocalization.surj (nonZeroDivisors T) x).choose.1 /
    g (IsLocalization.surj (nonZeroDivisors T) x).choose.2

variable {g} (hmul : ∀ x y, g (x * y) = g x * g y) (h0 : ∀ x, g x = 0 ↔ x = 0)
include hmul h0

theorem fractionRingValue_eq_div (x : FractionRing T) (n d : T) (hd : d ≠ 0)
    (hx : x * algebraMap T (FractionRing T) d = algebraMap T (FractionRing T) n) :
    fractionRingValue g x = g n / g d := by
  have hs := (IsLocalization.surj (nonZeroDivisors T) x).choose_spec
  set n' := (IsLocalization.surj (nonZeroDivisors T) x).choose.1
  set d' := (IsLocalization.surj (nonZeroDivisors T) x).choose.2
  have hd' : (d' : T) ≠ 0 := nonZeroDivisors.ne_zero d'.2
  have key : n * d' = n' * d := by
    apply IsFractionRing.injective T (FractionRing T)
    rw [map_mul, map_mul, ← hx, ← hs]; ring
  have hg := congrArg g key
  rw [hmul, hmul] at hg
  have hgd : g d ≠ 0 := fun h => hd ((h0 d).mp h)
  have hgd' : g d' ≠ 0 := fun h => hd' ((h0 _).mp h)
  unfold fractionRingValue
  rw [div_eq_div_iff hgd' hgd]
  exact hg.symm

theorem apply_one : g 1 = 1 := by
  have h := hmul 1 1
  rw [one_mul] at h
  have h1 : g 1 ≠ 0 := fun h' => one_ne_zero ((h0 1).mp h')
  exact (mul_eq_left₀ h1).mp h.symm

theorem fractionRingValue_algebraMap (t : T) : fractionRingValue g (algebraMap T (FractionRing T) t) = g t := by
  rw [fractionRingValue_eq_div hmul h0 _ t 1 one_ne_zero (by rw [map_one, mul_one]), apply_one hmul h0, div_one]

theorem exists_mul_algebraMap_eq_algebraMap (x : FractionRing T) : ∃ n d : T, d ≠ 0 ∧
    x * algebraMap T (FractionRing T) d = algebraMap T (FractionRing T) n := by
  obtain ⟨⟨n, d⟩, h⟩ := IsLocalization.surj (nonZeroDivisors T) x
  exact ⟨n, d, nonZeroDivisors.ne_zero d.2, h⟩

theorem fractionRingValue_mul (x y : FractionRing T) : fractionRingValue g (x * y) = fractionRingValue g x * fractionRingValue g y := by
  obtain ⟨n, d, hd, hx⟩ := exists_mul_algebraMap_eq_algebraMap hmul h0 x
  obtain ⟨n', d', hd', hy⟩ := exists_mul_algebraMap_eq_algebraMap hmul h0 y
  rw [fractionRingValue_eq_div hmul h0 x n d hd hx, fractionRingValue_eq_div hmul h0 y n' d' hd' hy,
    fractionRingValue_eq_div hmul h0 (x * y) (n * n') (d * d') (mul_ne_zero hd hd') (by
      rw [map_mul, map_mul, ← hx, ← hy]; ring), hmul, hmul, mul_div_mul_comm]

theorem fractionRingValue_eq_zero (x : FractionRing T) : fractionRingValue g x = 0 ↔ x = 0 := by
  obtain ⟨n, d, hd, hx⟩ := exists_mul_algebraMap_eq_algebraMap hmul h0 x
  rw [fractionRingValue_eq_div hmul h0 x n d hd hx]
  have hgd : g d ≠ 0 := fun h => hd ((h0 d).mp h)
  rw [div_eq_zero_iff, or_iff_left hgd, h0]
  constructor
  · rintro rfl
    rw [map_zero] at hx
    exact (mul_eq_zero.mp hx).resolve_right
      ((map_ne_zero_iff _ (IsFractionRing.injective T (FractionRing T))).mpr hd)
  · rintro rfl
    rw [zero_mul] at hx
    exact IsFractionRing.injective T (FractionRing T) (by rw [← hx, map_zero])

theorem fractionRingValue_add_le_max (hadd : ∀ x y, g (x + y) ≤ max (g x) (g y)) (x y : FractionRing T) :
    fractionRingValue g (x + y) ≤ max (fractionRingValue g x) (fractionRingValue g y) := by
  obtain ⟨n, d, hd, hx⟩ := exists_mul_algebraMap_eq_algebraMap hmul h0 x
  obtain ⟨n', d', hd', hy⟩ := exists_mul_algebraMap_eq_algebraMap hmul h0 y
  have hgd : g d ≠ 0 := fun h => hd ((h0 d).mp h)
  have hgd' : g d' ≠ 0 := fun h => hd' ((h0 _).mp h)
  rw [fractionRingValue_eq_div hmul h0 x n d hd hx, fractionRingValue_eq_div hmul h0 y n' d' hd' hy,
    fractionRingValue_eq_div hmul h0 (x + y) (n * d' + n' * d) (d * d') (mul_ne_zero hd hd') (by
      rw [map_add, map_mul, map_mul, map_mul, ← hx, ← hy]; ring), hmul]
  have e1 : g n / g d = g n * g d' / (g d * g d') := by field_simp
  have e2 : g n' / g d' = g n' * g d / (g d * g d') := by field_simp
  rw [e1, e2]
  have hs : g (n * d' + n' * d) ≤ max (g n * g d') (g n' * g d) := by
    rw [← hmul, ← hmul]; exact hadd _ _
  rcases le_total (g n * g d') (g n' * g d) with h | h
  · rw [max_eq_right h] at hs
    exact (div_le_div_of_nonneg_right hs zero_le).trans (le_max_right _ _)
  · rw [max_eq_left h] at hs
    exact (div_le_div_of_nonneg_right hs zero_le).trans (le_max_left _ _)

noncomputable def fractionRingAbsoluteValue (hadd : ∀ x y, g (x + y) ≤ max (g x) (g y)) :
    AbsoluteValue (FractionRing T) ℝ where
  toFun x := (fractionRingValue g x : ℝ)
  map_mul' x y := by simp only [fractionRingValue_mul hmul h0, NNReal.coe_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by rw [NNReal.coe_eq_zero, fractionRingValue_eq_zero hmul h0]
  add_le' x y := by
    have := fractionRingValue_add_le_max hmul h0 hadd x y
    calc (fractionRingValue g (x + y) : ℝ) ≤ max (fractionRingValue g x : ℝ) (fractionRingValue g y) := by exact_mod_cast this
      _ ≤ _ := max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)

end
end Desingularization.PowerSeriesHomomorphisms.GaussNormExtension
