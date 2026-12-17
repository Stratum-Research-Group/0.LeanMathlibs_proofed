import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_add_lt_of_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem norm_add_le_of_le {a b : Ω} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

def IsNearOne (z : Ω) : Prop := ‖z - 1‖ < 1

theorem IsNearOne.norm_eq_one {z : Ω} (h : IsNearOne z) : ‖z‖ = 1 := by
  have h1 : ‖(1 : Ω)‖ = 1 := norm_one
  have : z = 1 + (z - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact (ne_of_lt h).symm), h1]
  exact max_eq_left h.le

theorem IsNearOne.mul {z z' : Ω} (h : IsNearOne z) (h' : IsNearOne z') : IsNearOne (z * z') := by
  have : z * z' - 1 = z * (z' - 1) + (z - 1) := by ring
  unfold IsNearOne; rw [this]
  exact norm_add_lt_of_lt (by rw [norm_mul, h.norm_eq_one, one_mul]; exact h') h

theorem IsNearOne.inv {z : Ω} (h : IsNearOne z) : IsNearOne z⁻¹ := by
  have hz : z ≠ 0 := by
    intro h0; have := h.norm_eq_one; rw [h0, norm_zero] at this; exact zero_ne_one this
  have : z⁻¹ - 1 = -(z - 1) / z := by field_simp; ring
  unfold IsNearOne; rw [this, norm_div, norm_neg, h.norm_eq_one, div_one]; exact h

theorem IsNearOne.pow {z : Ω} (h : IsNearOne z) (n : ℕ) : IsNearOne (z ^ n) := by
  induction n with
  | zero => unfold IsNearOne; simp
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem IsNearOne.zpow {z : Ω} (h : IsNearOne z) (n : ℤ) : IsNearOne (z ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact h.pow n
  · rw [zpow_negSucc]; exact (h.pow _).inv

theorem IsNearOne.prod {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsNearOne (f i)) : IsNearOne (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsNearOne (fun _ _ ha hb => ha.mul hb) (by unfold IsNearOne; simp) h

section
variable {R : Subalgebra k Ω} (π : R →ₐ[k] Ω)

def IsFractionDefinedAt (s : Ω) : Prop := ∃ a b : R, π b ≠ 0 ∧ s = (a : Ω) / b

open Classical in
noncomputable def evalFraction (s : Ω) : Ω :=
  if h : IsFractionDefinedAt π s then π h.choose / π h.choose_spec.choose else 0

variable {π}

theorem coe_ne_zero_of_apply_ne_zero {b : R} (hb : π b ≠ 0) : (b : Ω) ≠ 0 := by
  intro h; apply hb; rw [show b = 0 from Subtype.ext h, map_zero]

theorem evalFraction_eq_of_eq_div {s : Ω} {a b : R} (hb : π b ≠ 0) (hs : s = (a : Ω) / b) : evalFraction π s = π a / π b := by
  have hg : IsFractionDefinedAt π s := ⟨a, b, hb, hs⟩
  rw [evalFraction, dif_pos hg]
  obtain ⟨hb', hs'⟩ := hg.choose_spec.choose_spec
  set a' := hg.choose
  set b' := hg.choose_spec.choose
  have h1 : (a : Ω) * b' = a' * b := by
    rw [← div_eq_div_iff (coe_ne_zero_of_apply_ne_zero hb) (coe_ne_zero_of_apply_ne_zero hb'), ← hs, ← hs']
  have h2 : a * b' = a' * b := Subtype.ext h1
  have h3 := congrArg π h2
  rw [map_mul, map_mul] at h3
  rw [div_eq_div_iff hb' hb]; exact h3.symm

theorem isFractionDefinedAt_coe (r : R) : IsFractionDefinedAt π r := ⟨r, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem evalFraction_coe (r : R) : evalFraction π r = π r := by
  rw [evalFraction_eq_of_eq_div (a := r) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]

theorem isFractionDefinedAt_add {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) : IsFractionDefinedAt π (s + t) ∧ evalFraction π (s + t) = evalFraction π s + evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b + c / d = ((a * d + b * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbd he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_add, map_mul]; field_simp

theorem isFractionDefinedAt_mul {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) : IsFractionDefinedAt π (s * t) ∧ evalFraction π (s * t) = evalFraction π s * evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b * (c / d) = ((a * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbd he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_mul]; field_simp

theorem isFractionDefinedAt_div {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) (h0 : evalFraction π t ≠ 0) :
    IsFractionDefinedAt π (s / t) ∧ evalFraction π (s / t) = evalFraction π s / evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  rw [evalFraction_eq_of_eq_div hd rfl] at h0
  have hc : π c ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hbc : π (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
  have he : (a : Ω) / b / (c / d) = ((a * d : R) : Ω) / ((b * c : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd, coe_ne_zero_of_apply_ne_zero hc]
  refine ⟨⟨_, _, hbc, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbc he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_mul]; field_simp
end

end IntegralFractions

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

variable {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)

def monomialCoord (j : Fin C.r) : C.R := ⟨C.x j, (C.x_mem j).1⟩

noncomputable def monomialNumerator (a : Fin C.r → ℤ) : C.R := ∏ j, monomialCoord C j ^ (a j).toNat

noncomputable def monomialDenominator (a : Fin C.r → ℤ) : C.R := ∏ j, monomialCoord C j ^ (-a j).toNat

theorem coe_monomialNumerator (a : Fin C.r → ℤ) : (monomialNumerator C a : Ω) = ∏ j, C.x j ^ (a j).toNat := by
  simp [monomialNumerator, monomialCoord]

theorem coe_monomialDenominator (a : Fin C.r → ℤ) : (monomialDenominator C a : Ω) = ∏ j, C.x j ^ (-a j).toNat := by
  simp [monomialDenominator, monomialCoord]

theorem laurentMonomial_eq_div (a : Fin C.r → ℤ) : laurentMonomial C.x a = (monomialNumerator C a : Ω) / monomialDenominator C a := by
  rw [coe_monomialNumerator, coe_monomialDenominator, laurentMonomial]; exact prod_zpow_eq_div _ C.monomialCoords_ne_zero a

variable {C} {π : C.R →ₐ[k] Ω}

theorem norm_apply_monomialCoord (hπ : IsValuationPoint C.R C.x π) (j : Fin C.r) : ‖π (monomialCoord C j)‖ = ‖C.x j‖ := hπ.2 j (monomialCoord C j) rfl

theorem apply_monomialCoord_ne_zero (hπ : IsValuationPoint C.R C.x π) (j : Fin C.r) : π (monomialCoord C j) ≠ 0 := by
  intro h; have := norm_apply_monomialCoord hπ j; rw [h, norm_zero] at this
  exact C.monomialCoords_ne_zero j (norm_eq_zero.1 this.symm)

theorem map_prod_monomialCoord_pow (n : Fin C.r → ℕ) : π (∏ j, monomialCoord C j ^ n j) = ∏ j, π (monomialCoord C j) ^ n j := by
  rw [map_prod]; simp only [map_pow]

theorem apply_monomialDenominator_ne_zero (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) : π (monomialDenominator C a) ≠ 0 := by
  rw [monomialDenominator, map_prod_monomialCoord_pow]; exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (apply_monomialCoord_ne_zero hπ j)

theorem evalFraction_laurentMonomial (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) :
    IsFractionDefinedAt π (laurentMonomial C.x a) ∧ evalFraction π (laurentMonomial C.x a) = ∏ j, π (monomialCoord C j) ^ a j := by
  refine ⟨⟨monomialNumerator C a, monomialDenominator C a, apply_monomialDenominator_ne_zero hπ a, laurentMonomial_eq_div C a⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div (apply_monomialDenominator_ne_zero hπ a) (laurentMonomial_eq_div C a), prod_zpow_eq_div _ (apply_monomialCoord_ne_zero hπ) a, monomialNumerator, monomialDenominator, map_prod_monomialCoord_pow, map_prod_monomialCoord_pow]

theorem norm_evalFraction_laurentMonomial (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) : ‖evalFraction π (laurentMonomial C.x a)‖ = ‖laurentMonomial C.x a‖ := by
  rw [(evalFraction_laurentMonomial hπ a).2, laurentMonomial, norm_prod, norm_prod]
  simp only [norm_zpow, norm_apply_monomialCoord hπ]

theorem norm_evalFraction_laurentMonomial_sub_lt (hπ : IsValuationPoint C.R C.x π) (hB : ∀ j, ‖π (monomialCoord C j) - C.x j‖ < ‖C.x j‖) (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a‖ < ‖laurentMonomial C.x a‖ := by
  have hx : ∀ j, C.x j ≠ 0 := C.monomialCoords_ne_zero
  set ρ : Fin C.r → Ω := fun j => π (monomialCoord C j) / C.x j
  have hρ : ∀ j, IsNearOne (ρ j) := fun j => by
    unfold IsNearOne
    have : ρ j - 1 = (π (monomialCoord C j) - C.x j) / C.x j := by simp only [ρ]; field_simp [hx j]
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 (hx j))]; exact hB j
  have hN : IsNearOne (∏ j, ρ j ^ a j) := IsNearOne.prod _ _ fun j _ => (hρ j).zpow (a j)
  have hm0 : laurentMonomial C.x a ≠ 0 := by
    rw [laurentMonomial]; exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx j)
  have he : evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a = (∏ j, ρ j ^ a j - 1) * laurentMonomial C.x a := by
    rw [(evalFraction_laurentMonomial hπ a).2, sub_mul, one_mul, laurentMonomial, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_zpow]; simp only [ρ]; rw [div_mul_cancel₀ _ (hx j)]
  rw [he, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hm0) hN

end IntegralFractions

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
