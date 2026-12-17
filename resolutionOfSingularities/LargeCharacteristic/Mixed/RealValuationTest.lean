import Mathlib
import LargeCharacteristic.RealValuation

noncomputable section

namespace LargeCharacteristic.Mixed

open IsLocalRing

section Test

variable {K : Type*} [Field K]

private def rvtSet (V : ValuationSubring K) (a y : K) : Set ℝ :=
  {q | ∃ m : ℤ, ∃ n : ℕ, 0 < n ∧ q ≤ (m : ℝ) / n ∧ y ^ n * a ^ (-m) ∈ V}

private def rvtVal (V : ValuationSubring K) (a y : K) : ℝ :=
  sSup (rvtSet V a y)

private theorem rvt_zpow_mem_iff (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (k : ℤ) : a ^ k ∈ V ↔ 0 ≤ k := by
  constructor
  · intro h
    by_contra hk
    push Not at hk
    apply ha
    have e : a⁻¹ = a ^ k * a ^ (-k - 1) := by
      rw [← zpow_add₀ ha0, show k + (-k - 1) = -1 by ring, zpow_neg_one]
    rw [e]
    refine mul_mem h ?_
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show (0 : ℤ) ≤ -k - 1 by omega)
    rw [hn, zpow_natCast]
    exact pow_mem haV n
  · intro hk
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [zpow_natCast]
    exact pow_mem haV n

private theorem rvt_nonempty (V : ValuationSubring K) {a : K}
    (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) (y : K) : (rvtSet V a y).Nonempty := by
  obtain ⟨N, hN⟩ := hK y
  refine ⟨((-(N : ℤ) : ℤ) : ℝ) / ((1 : ℕ) : ℝ), -(N : ℤ), 1, one_pos, le_rfl, ?_⟩
  rw [neg_neg, zpow_natCast, pow_one, mul_comm]
  exact hN

private theorem rvt_bdd (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y : K} (hy : y ≠ 0) :
    BddAbove (rvtSet V a y) := by
  obtain ⟨N, hN⟩ := hK y⁻¹
  refine ⟨N, ?_⟩
  rintro q ⟨m, n, hn, hq, hmem⟩
  refine hq.trans ?_
  have hprod : (a ^ N * y⁻¹) ^ n * (y ^ n * a ^ (-m)) = a ^ (((N * n : ℕ) : ℤ) + -m) := by
    rw [zpow_add₀ ha0, zpow_natCast, mul_pow, inv_pow, pow_mul, mul_assoc,
      ← mul_assoc ((y ^ n)⁻¹), inv_mul_cancel₀ (pow_ne_zero n hy), one_mul]
  have h0 := (rvt_zpow_mem_iff V haV ha0 ha _).1 (hprod ▸ mul_mem (pow_mem hN n) hmem)
  have h1 : m ≤ (N : ℤ) * n := by push_cast at h0; linarith
  rw [div_le_iff₀ (by exact_mod_cast hn)]
  exact_mod_cast h1

private theorem rvt_le (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y : K} (hy : y ≠ 0) {m : ℤ} {n : ℕ}
    (hn : 0 < n) (h : y ^ n * a ^ (-m) ∈ V) : (m : ℝ) / n ≤ rvtVal V a y :=
  le_csSup (rvt_bdd V haV ha0 ha hK hy) ⟨m, n, hn, le_rfl, h⟩

private theorem rvt_nonneg (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {u : K} (hu : u ∈ V) (hu0 : u ≠ 0) :
    0 ≤ rvtVal V a u := by
  have := rvt_le V haV ha0 ha hK hu0 (m := 0) one_pos (by simpa using hu)
  simpa using this

private theorem rvt_one_le (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) : 1 ≤ rvtVal V a a := by
  have := rvt_le V haV ha0 ha hK ha0 (m := 1) one_pos (by simp [ha0])
  simpa using this

private theorem rvt_add_le_mul (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y z : K} (hy : y ≠ 0)
    (hz : z ≠ 0) : rvtVal V a y + rvtVal V a z ≤ rvtVal V a (y * z) := by
  by_contra hlt
  push Not at hlt
  set ε := (rvtVal V a y + rvtVal V a z - rvtVal V a (y * z)) / 2 with hε
  obtain ⟨q1, ⟨m1, n1, hn1, hq1, h1⟩, hlt1⟩ :=
    exists_lt_of_lt_csSup (rvt_nonempty V hK y) (show rvtVal V a y - ε < rvtVal V a y by linarith)
  obtain ⟨q2, ⟨m2, n2, hn2, hq2, h2⟩, hlt2⟩ :=
    exists_lt_of_lt_csSup (rvt_nonempty V hK z) (show rvtVal V a z - ε < rvtVal V a z by linarith)
  have hmem : (y * z) ^ (n1 * n2) * a ^ (-(m1 * n2 + m2 * n1)) ∈ V := by
    have := mul_mem (pow_mem h1 n2) (pow_mem h2 n1)
    convert this using 1
    rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← zpow_natCast (a ^ (-m1)),
      ← zpow_natCast (a ^ (-m2)), ← zpow_mul, ← zpow_mul,
      show -(m1 * (n2 : ℤ) + m2 * n1) = -m1 * n2 + -m2 * n1 by ring, zpow_add₀ ha0,
      mul_comm n2 n1]
    ring
  have hle := rvt_le V haV ha0 ha hK (mul_ne_zero hy hz) (Nat.mul_pos hn1 hn2) hmem
  have e : (((m1 * n2 + m2 * n1 : ℤ) : ℝ)) / ((n1 * n2 : ℕ) : ℝ) = (m1 : ℝ) / n1 + (m2 : ℝ) / n2 := by
    have : (n1 : ℝ) ≠ 0 := by exact_mod_cast hn1.ne'
    have : (n2 : ℝ) ≠ 0 := by exact_mod_cast hn2.ne'
    push_cast
    field_simp
  rw [e] at hle
  linarith

private theorem rvt_mul_le_add (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y z : K} (hy : y ≠ 0)
    (hz : z ≠ 0) : rvtVal V a (y * z) ≤ rvtVal V a y + rvtVal V a z := by
  by_contra hlt
  push Not at hlt
  obtain ⟨q, ⟨m, n, hn, hq, h⟩, hlt'⟩ := exists_lt_of_lt_csSup (rvt_nonempty V hK (y * z)) hlt
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  set δ := (m : ℝ) / n - (rvtVal V a y + rvtVal V a z) with hδ
  have hδpos : 0 < δ := by linarith
  obtain ⟨d, hd⟩ := exists_nat_gt (2 / (n * δ))
  have hdpos : (0 : ℝ) < d := lt_trans (by positivity) hd
  have hd' : 2 < (d : ℝ) * (n * δ) := (div_lt_iff₀ (by positivity)).1 hd
  set N := n * d with hN
  set m1 : ℤ := ⌊(N : ℝ) * rvtVal V a y⌋ + 1 with hm1
  set m2 : ℤ := ⌊(N : ℝ) * rvtVal V a z⌋ + 1 with hm2
  have hNpos : (0 : ℝ) < N := by rw [hN]; push_cast; positivity
  have hm1a : (N : ℝ) * rvtVal V a y < m1 := by rw [hm1]; push_cast; exact Int.lt_floor_add_one _
  have hm2a : (N : ℝ) * rvtVal V a z < m2 := by rw [hm2]; push_cast; exact Int.lt_floor_add_one _
  have hm1b : (m1 : ℝ) ≤ N * rvtVal V a y + 1 := by
    rw [hm1]; push_cast; linarith [Int.floor_le ((N : ℝ) * rvtVal V a y)]
  have hm2b : (m2 : ℝ) ≤ N * rvtVal V a z + 1 := by
    rw [hm2]; push_cast; linarith [Int.floor_le ((N : ℝ) * rvtVal V a z)]
  have hNn : 0 < N := by exact_mod_cast hNpos
  have h1 : y ^ N * a ^ (-m1) ∉ V := by
    intro hmem
    have := rvt_le V haV ha0 ha hK hy hNn hmem
    rw [div_le_iff₀ hNpos] at this
    linarith
  have h2 : z ^ N * a ^ (-m2) ∉ V := by
    intro hmem
    have := rvt_le V haV ha0 ha hK hz hNn hmem
    rw [div_le_iff₀ hNpos] at this
    linarith
  have i1 := (V.mem_or_inv_mem (y ^ N * a ^ (-m1))).resolve_left h1
  have i2 := (V.mem_or_inv_mem (z ^ N * a ^ (-m2))).resolve_left h2
  have ht : (y * z) ^ N * a ^ (-(m * d)) ∈ V := by
    have := pow_mem h d
    convert this using 1
    rw [mul_pow ((y * z) ^ n), ← pow_mul, ← zpow_natCast (a ^ (-m)), ← zpow_mul, hN, neg_mul]
  have hprod := mul_mem (mul_mem i1 i2) ht
  have e : (y ^ N * a ^ (-m1))⁻¹ * (z ^ N * a ^ (-m2))⁻¹ * ((y * z) ^ N * a ^ (-(m * d))) =
      a ^ (m1 + m2 + -(m * d)) := by
    rw [zpow_add₀ ha0, zpow_add₀ ha0, mul_inv, mul_inv, ← zpow_neg, ← zpow_neg, neg_neg,
      neg_neg, mul_pow]
    have hyN : y ^ N ≠ 0 := pow_ne_zero _ hy
    have hzN : z ^ N ≠ 0 := pow_ne_zero _ hz
    field_simp
  rw [e, rvt_zpow_mem_iff V haV ha0 ha] at hprod
  have hmd : (N : ℝ) * ((m : ℝ) / n) = d * m := by
    rw [hN]; push_cast; field_simp
  have hNR : (N : ℝ) = n * d := by rw [hN]; push_cast; ring
  have hexp : (d : ℝ) * (n * δ) = d * m - N * rvtVal V a y - N * rvtVal V a z := by
    rw [hδ, hNR]; field_simp; ring
  have key : ((m1 + m2 : ℤ) : ℝ) < ((m * d : ℤ) : ℝ) := by
    push_cast
    linarith
  have : m1 + m2 < m * d := by exact_mod_cast key
  omega

private theorem rvt_mul (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y z : K} (hy : y ≠ 0)
    (hz : z ≠ 0) : rvtVal V a (y * z) = rvtVal V a y + rvtVal V a z :=
  le_antisymm (rvt_mul_le_add V haV ha0 ha hK hy hz) (rvt_add_le_mul V haV ha0 ha hK hy hz)

private theorem rvt_min_le_add (V : ValuationSubring K) {a : K} (haV : a ∈ V) (ha0 : a ≠ 0)
    (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) {y z : K} (hy : y ≠ 0)
    (hz : z ≠ 0) (hyz : y + z ≠ 0) :
    min (rvtVal V a y) (rvtVal V a z) ≤ rvtVal V a (y + z) := by
  rcases V.mem_or_inv_mem (z / y) with h | h
  · have e : y + z = y * (1 + z / y) := by field_simp
    have hne : 1 + z / y ≠ 0 := by
      intro h0; apply hyz; rw [e, h0, mul_zero]
    have := rvt_nonneg V haV ha0 ha hK (add_mem (one_mem V) h) hne
    rw [e, rvt_mul V haV ha0 ha hK hy hne]
    linarith [min_le_left (rvtVal V a y) (rvtVal V a z)]
  · rw [inv_div] at h
    have e : y + z = z * (1 + y / z) := by field_simp; ring
    have hne : 1 + y / z ≠ 0 := by
      intro h0; apply hyz; rw [e, h0, mul_zero]
    have := rvt_nonneg V haV ha0 ha hK (add_mem (one_mem V) h) hne
    rw [e, rvt_mul V haV ha0 ha hK hz hne]
    linarith [min_le_right (rvtVal V a y) (rvtVal V a z)]

theorem realValuationTest_of_valuationSubring (V : ValuationSubring K) {a : K} (haV : a ∈ V)
    (ha0 : a ≠ 0) (ha : a⁻¹ ∉ V) (hK : ∀ y : K, ∃ n : ℕ, a ^ n * y ∈ V) :
    ∃ v : RealValuation K, (∀ y ∈ V, 0 ≤ v y) ∧ 0 < v a := by
  classical
  let f : K → WithTop ℝ := fun y => if y = 0 then ⊤ else ((rvtVal V a y : ℝ) : WithTop ℝ)
  have h1 : rvtVal V a 1 = 0 := by
    have := rvt_mul V haV ha0 ha hK (one_ne_zero (α := K)) (one_ne_zero (α := K))
    rw [mul_one] at this
    linarith
  have hf0 : f 0 = ⊤ := by simp [f]
  have hf1 : f 1 = 0 := by simp [f, h1]
  have hadd : ∀ x y, min (f x) (f y) ≤ f (x + y) := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    by_cases hxy : x + y = 0
    · simp [f, hxy]
    simp only [f, hx, hy, hxy, if_false]
    rw [← WithTop.coe_min, WithTop.coe_le_coe]
    exact rvt_min_le_add V haV ha0 ha hK hx hy hxy
  have hmul : ∀ x y, f (x * y) = f x + f y := by
    intro x y
    by_cases hx : x = 0
    · simp [f, hx]
    by_cases hy : y = 0
    · simp [f, hy]
    simp only [f, hx, hy, mul_ne_zero hx hy, if_false]
    rw [rvt_mul V haV ha0 ha hK hx hy, WithTop.coe_add]
  refine ⟨AddValuation.of f hf0 hf1 hadd hmul, ?_, ?_⟩
  · intro y hyV
    rw [AddValuation.of_apply]
    by_cases hy : y = 0
    · simp [f, hy]
    simp only [f, hy, if_false]
    exact WithTop.coe_le_coe.2 (rvt_nonneg V haV ha0 ha hK hyV hy)
  · rw [AddValuation.of_apply]
    simp only [f, ha0, if_false]
    exact WithTop.coe_lt_coe.2 (lt_of_lt_of_le one_pos (rvt_one_le V haV ha0 ha hK))

theorem realValuationTest_of_localSubring (B : Subring K) [IsNoetherianRing B] [IsLocalRing B]
    [IsFractionRing B K] (hB : ringKrullDim B = 1) {a : B} (ha : a ∈ nonunits B) (ha0 : a ≠ 0) :
    ∃ v : RealValuation K, (∀ b : B, 0 ≤ v (b : K)) ∧ 0 < v (a : K) := by
  obtain ⟨V, hBV, hloc⟩ := LocalSubring.exists_le_valuationSubring (⟨B⟩ : LocalSubring K)
  have hdim : Ring.KrullDimLE 1 B := Ring.krullDimLE_iff.mpr (by rw [hB]; rfl)
  have haK0 : (a : K) ≠ 0 := fun h => ha0 (Subtype.ext h)
  have haV : (a : K) ∈ V := hBV a.2
  have haV' : (a : K)⁻¹ ∉ V := by
    intro h
    have hu : IsUnit (Subring.inclusion hBV a) :=
      isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, h⟩, Subtype.ext (mul_inv_cancel₀ haK0)⟩
    exact ha (isUnit_of_map_unit _ _ hu)
  have e : ∀ u : B, algebraMap B K u = (u : K) := fun _ => rfl
  have hK : ∀ y : K, ∃ n : ℕ, (a : K) ^ n * y ∈ V := by
    intro y
    obtain ⟨b, c, hc, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    have hc0 : c ≠ 0 := nonZeroDivisors.ne_zero hc
    have hrad : a ∈ (Ideal.span {c}).radical := by
      rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
      rintro J ⟨hcJ, hJ⟩
      have hJ0 : J ≠ ⊥ := by
        intro h
        rw [h] at hcJ
        exact hc0 (by simpa using hcJ (Ideal.mem_span_singleton_self c))
      rw [IsLocalRing.eq_maximalIdeal (hJ.isMaximal_of_ne_bot hJ0)]
      exact ha
    obtain ⟨n, hn⟩ := hrad
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 hn
    refine ⟨n, ?_⟩
    have hcK : (c : K) ≠ 0 := fun h => hc0 (Subtype.ext h)
    have hac : (a : K) ^ n = (d : K) * (c : K) := by
      have := congrArg Subtype.val hd
      push_cast at this
      exact this.symm
    have : (a : K) ^ n * (algebraMap B K b / algebraMap B K c) = ((d * b : B) : K) := by
      rw [e, e, hac]
      push_cast
      field_simp
    rw [this]
    exact hBV (d * b).2
  obtain ⟨v, hv1, hv2⟩ := realValuationTest_of_valuationSubring V haV haK0 haV' hK
  exact ⟨v, fun b => hv1 _ (hBV b.2), hv2⟩

variable {A : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra A K]
  [IsFractionRing A K]

theorem realValuationTest_exists_localSubring {x : K} (hx : ¬ IsIntegral A x) :
    ∃ B : Subring K, (∀ a : A, algebraMap A K a ∈ B) ∧ IsNoetherianRing B ∧ IsLocalRing B ∧
      IsFractionRing B K ∧ ringKrullDim B = 1 ∧ ∃ h : x⁻¹ ∈ B, (⟨x⁻¹, h⟩ : B) ∈ nonunits B := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isIntegral_zero
  let R : Subalgebra A K := Algebra.adjoin A {x⁻¹}
  let R' : Subring K := R.toSubring
  have hRn : IsNoetherianRing R := isNoetherianRing_of_fg ⟨{x⁻¹}, by simp [R]⟩
  have : IsNoetherianRing R' := hRn
  have hxR : x⁻¹ ∈ R' := Algebra.subset_adjoin rfl
  let t : R' := ⟨x⁻¹, hxR⟩
  have ht : ¬ IsUnit t := by
    rintro ⟨u, hu⟩
    have h1 : ((u⁻¹ : R'ˣ) : R') * t = 1 := by rw [← hu]; exact u.inv_mul
    have hv : (((u⁻¹ : R'ˣ) : R') : K) = x := by
      have h2 := congrArg Subtype.val h1
      have h3 : (((u⁻¹ : R'ˣ) : R') : K) * x⁻¹ = 1 := h2
      field_simp at h3
      exact h3
    have hmem : x ∈ R := by rw [← hv]; exact ((u⁻¹ : R'ˣ) : R').2
    have hint : IsIntegral R x := by
      have := isIntegral_algebraMap (R := R) (A := K) (x := ⟨x, hmem⟩)
      simpa using this
    exact hx (isIntegral_of_isIntegral_adjoin_of_mul_eq_one x x⁻¹ (inv_mul_cancel₀ hx0) hint)
  have hspan : Ideal.span {t} ≠ ⊤ := by
    rwa [Ne, Ideal.span_singleton_eq_top]
  obtain ⟨P, hP⟩ := Ideal.nonempty_minimalPrimes hspan
  have hPp : P.IsPrime := hP.1.1
  have htP : t ∈ P := hP.1.2 (Ideal.mem_span_singleton_self t)
  let B : Subring K := (LocalSubring.ofPrime R' P).toSubring
  have : IsLocalization.AtPrime B P := inferInstance
  have hBn : IsNoetherianRing B := IsLocalization.isNoetherianRing P.primeCompl B inferInstance
  have hAB : ∀ a : A, algebraMap A K a ∈ B := fun a =>
    LocalSubring.le_ofPrime R' P (Subalgebra.algebraMap_mem R a)
  refine ⟨B, hAB, hBn, inferInstance, ?_, ?_, LocalSubring.le_ofPrime R' P hxR, ?_⟩
  · refine IsFractionRing.of_field B K fun z => ?_
    obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (A := A) z
    exact ⟨⟨_, hAB p⟩, ⟨_, hAB q⟩, rfl⟩
  · rw [IsLocalization.AtPrime.ringKrullDim_eq_height P B]
    have hle : P.height ≤ 1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ P hP
    have hne : P.height ≠ 0 := by
      rw [Ne, Ideal.height_eq_zero_iff_eq_bot]
      intro h
      rw [h] at htP
      have : t = 0 := by simpa using htP
      exact inv_ne_zero hx0 (congrArg Subtype.val this)
    have : P.height = 1 := le_antisymm hle (Order.one_le_iff_ne_zero.mpr hne)
    rw [this]
    rfl
  · intro hu
    have := (IsLocalization.AtPrime.isUnit_to_map_iff B P t).1 hu
    exact this htP

theorem realValuationTest_exists_of_not_isIntegral {x : K} (hx : ¬ IsIntegral A x) :
    ∃ v : RealValuation K, (∀ a : A, 0 ≤ v (algebraMap A K a)) ∧ v x < 0 := by
  have hx0 : x ≠ 0 := by rintro rfl; exact hx isIntegral_zero
  obtain ⟨B, hAB, hN, hL, hF, hd, hxB, hnu⟩ := realValuationTest_exists_localSubring (A := A) hx
  have := hN
  have := hL
  have := hF
  have hne : (⟨x⁻¹, hxB⟩ : B) ≠ 0 := fun h => inv_ne_zero hx0 (congrArg Subtype.val h)
  obtain ⟨v, hv0, hvpos⟩ := realValuationTest_of_localSubring B hd hnu hne
  refine ⟨v, fun a => hv0 ⟨_, hAB a⟩, ?_⟩
  have h1 : v x + v x⁻¹ = 0 := by rw [← v.map_mul, mul_inv_cancel₀ hx0, v.map_one]
  have hvpos' : 0 < v x⁻¹ := hvpos
  have hxt : v x ≠ ⊤ := by
    intro h; rw [h, top_add] at h1; exact WithTop.top_ne_zero h1
  have hit : v x⁻¹ ≠ ⊤ := by
    intro h; rw [h, add_top] at h1; exact WithTop.top_ne_zero h1
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hxt
  obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 hit
  rw [← hs, ← hr] at h1
  rw [← hr] at hvpos'
  rw [← hs]
  have h2 : s + r = 0 := by exact_mod_cast h1
  have h3 : 0 < r := by exact_mod_cast hvpos'
  exact_mod_cast (by linarith : s < 0)

end Test

end LargeCharacteristic.Mixed

end
