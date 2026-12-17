import Mathlib
universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm

section
variable {D : Type u} [CommRing D] [IsDomain D]

structure IsMultiplicativeNorm (N : D → ℝ) : Prop where
  mul : ∀ a b, N (a * b) = N a * N b
  add : ∀ a b, N (a + b) ≤ max (N a) (N b)
  nonneg : ∀ a, 0 ≤ N a
  eq_zero : ∀ a, N a = 0 ↔ a = 0
  one : N 1 = 1

variable {N : D → ℝ} (hN : IsMultiplicativeNorm N)

include hN in
lemma IsMultiplicativeNorm.pos {a : D} (ha : a ≠ 0) : 0 < N a :=
  lt_of_le_of_ne (hN.nonneg a) (fun h => ha ((hN.eq_zero a).1 h.symm))

noncomputable def valuationFunction (N : D → ℝ) (q : FractionRing D) : ℝ :=
  N (Classical.choose (IsFractionRing.div_surjective (A := D) q)) /
    N (Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := D) q)))

include hN in
theorem valuation_div (a b : D) (hb : b ≠ 0) :
    valuationFunction N (algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b) = N a / N b := by
  unfold valuationFunction
  set q := algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b
  obtain ⟨hb', hq⟩ :=
    Classical.choose_spec (Classical.choose_spec (IsFractionRing.div_surjective (A := D) q))
  set a' := Classical.choose (IsFractionRing.div_surjective (A := D) q)
  set b' := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := D) q))
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have inj := IsFractionRing.injective D (FractionRing D)
  have hB : algebraMap D (FractionRing D) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hB' : algebraMap D (FractionRing D) b' ≠ 0 :=
    fun h => hb'0 (inj (h.trans (map_zero _).symm))
  have e : a' * b = a * b' := by
    apply inj
    rw [map_mul, map_mul]
    have := hq
    rw [div_eq_div_iff hB' hB] at this
    exact this
  have h1 := congrArg N e
  rw [hN.mul, hN.mul] at h1
  rw [div_eq_div_iff (hN.pos hb'0).ne' (hN.pos hb).ne']
  exact h1

theorem exists_eq_div (q : FractionRing D) :
    ∃ a b : D, b ≠ 0 ∧ q = algebraMap D (FractionRing D) a / algebraMap D (FractionRing D) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := D) q
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

lemma algebraMap_ne_zero {b : D} (hb : b ≠ 0) : algebraMap D (FractionRing D) b ≠ 0 := fun h =>
  hb (IsFractionRing.injective D (FractionRing D) (h.trans (map_zero _).symm))

include hN in
theorem valuation_algebraMap (a : D) : valuationFunction N (algebraMap D (FractionRing D) a) = N a := by
  have := valuation_div hN a 1 one_ne_zero
  rwa [map_one, div_one, hN.one, div_one] at this

include hN in
theorem valuation_mul (q r : FractionRing D) : valuationFunction N (q * r) = valuationFunction N q * valuationFunction N r := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_div r
  rw [div_mul_div_comm, ← map_mul, ← map_mul, valuation_div hN _ _ (mul_ne_zero hb hd), valuation_div hN _ _ hb,
    valuation_div hN _ _ hd, hN.mul, hN.mul, div_mul_div_comm]

include hN in
theorem valuation_add (q r : FractionRing D) : valuationFunction N (q + r) ≤ max (valuationFunction N q) (valuationFunction N r) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_div r
  have hB := algebraMap_ne_zero hb
  have hD := algebraMap_ne_zero hd
  rw [div_add_div _ _ hB hD, ← map_mul, ← map_mul, ← map_mul, ← map_add,
    valuation_div hN _ _ (mul_ne_zero hb hd), valuation_div hN _ _ hb, valuation_div hN _ _ hd]
  have pb := hN.pos hb
  have pd := hN.pos hd
  rw [hN.mul, div_le_iff₀ (mul_pos pb pd)]
  refine (hN.add _ _).trans ?_
  rw [hN.mul, hN.mul, max_mul_of_nonneg _ _ (mul_pos pb pd).le]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
  · field_simp

include hN in
theorem valuation_nonneg (q : FractionRing D) : 0 ≤ valuationFunction N q := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div q
  rw [valuation_div hN _ _ hb]
  exact div_nonneg (hN.nonneg a) (hN.nonneg b)

include hN in
theorem valuation_eq_zero_iff (q : FractionRing D) : valuationFunction N q = 0 ↔ q = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_div q
  have inj := IsFractionRing.injective D (FractionRing D)
  have hB := algebraMap_ne_zero hb
  rw [valuation_div hN _ _ hb, div_eq_zero_iff, div_eq_zero_iff, hN.eq_zero, hN.eq_zero]
  constructor
  · rintro (h | h)
    · rw [h, map_zero]; exact Or.inl rfl
    · exact absurd h hb
  · rintro (h | h)
    · exact Or.inl (inj (h.trans (map_zero _).symm))
    · exact absurd h hB

noncomputable def absoluteValue : AbsoluteValue (FractionRing D) ℝ where
  toFun := valuationFunction N
  map_mul' := valuation_mul hN
  nonneg' := valuation_nonneg hN
  eq_zero' := valuation_eq_zero_iff hN
  add_le' q r := (valuation_add hN q r).trans (max_le_add_of_nonneg (valuation_nonneg hN q) (valuation_nonneg hN r))

theorem absoluteValue_apply (q : FractionRing D) : absoluteValue hN q = valuationFunction N q := rfl

end
end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.MultiplicativeWeightNorm
