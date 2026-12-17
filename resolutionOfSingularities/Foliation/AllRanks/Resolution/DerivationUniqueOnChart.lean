import Foliation.AllRanks.Resolution.DerivationExtendsToRootExtension

universe u

noncomputable section

set_option synthInstance.maxHeartbeats 200000

namespace Foliation.AllRanks.Resolution.RootExtension

open Polynomial Resolution BlowupChartGenerators

variable {M : Type u} [CommRing M] {r : ℕ}

theorem radicalInChart_pow_eq (c : BlowupChartData M r) : c.radicalInChart ^ (c.denominator * c.exponent) = algebraMap M c.chartRing c.radicand := by
  apply Subtype.ext
  simp only [Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  exact radical_pow c

theorem generator_mul_radicalInChart_pow (c : BlowupChartData M r) (g : M) (n : ℕ) (hg : c.toAdjoinRadicalAway g * c.radicalInv ^ n ∈ c.chartRing) :
    (⟨_, hg⟩ : c.chartRing) * c.radicalInChart ^ n = algebraMap M c.chartRing g := by
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
  rw [show ((c.radicalInChart : c.chartRing) : c.AdjoinRadicalAway) = c.radical from rfl, mul_assoc, ← mul_pow, radicalInv_mul_radical, one_pow,
    mul_one]
  rfl

theorem eq_zero_of_leibniz_of_algebraMap {B : Type*} [CommRing B] (c : BlowupChartData M r) (φ : c.chartRing →+* B) (E : c.chartRing → B)
    (hadd : ∀ x y, E (x + y) = E x + E y) (hmul : ∀ x y, E (x * y) = φ x * E y + φ y * E x)
    (hM : ∀ f, E (algebraMap M c.chartRing f) = 0) (hwN : IsUnit ((c.denominator * c.exponent : ℕ) : B))
    (hpos : 1 ≤ c.denominator * c.exponent) (hs : ∀ b : B, φ c.radicalInChart * b = 0 → b = 0) : ∀ x, E x = 0 := by
  have hsk : ∀ k : ℕ, ∀ b : B, φ c.radicalInChart ^ k * b = 0 → b = 0 := by
    intro k
    induction k with
    | zero => intro b hb; simpa using hb
    | succ k ih =>
      intro b hb
      apply hs
      apply ih
      rw [← mul_assoc, ← pow_succ]
      exact hb
  have hpow : ∀ n : ℕ, E (c.radicalInChart ^ (n + 1)) = ((n + 1 : ℕ) : B) * φ c.radicalInChart ^ n * E c.radicalInChart := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, hmul, ih, _root_.map_pow]
      push_cast
      ring
  have h1 : E 1 = 0 := by
    have := hM 1
    rwa [_root_.map_one] at this
  have hE_s : E c.radicalInChart = 0 := by
    have h := hpow (c.denominator * c.exponent - 1)
    rw [Nat.sub_add_cancel hpos, radicalInChart_pow_eq, hM] at h
    have h' : φ c.radicalInChart ^ (c.denominator * c.exponent - 1) * (((c.denominator * c.exponent : ℕ) : B) * E c.radicalInChart) = 0 := by
      linear_combination -h
    have h'' := hsk _ _ h'
    exact (hwN.mul_right_eq_zero).mp h''
  have hE_pow : ∀ n : ℕ, E (c.radicalInChart ^ n) = 0 := by
    intro n
    cases n with
    | zero => rw [pow_zero, h1]
    | succ n => rw [hpow, hE_s, mul_zero]
  have hgen : ∀ (g : M) (n : ℕ) (hg : c.toAdjoinRadicalAway g * c.radicalInv ^ n ∈ c.chartRing), E ⟨_, hg⟩ = 0 := by
    intro g n hg
    have h := congrArg E (generator_mul_radicalInChart_pow c g n hg)
    rw [hmul, hM, hE_pow, mul_zero, zero_add, _root_.map_pow] at h
    exact hsk n _ h
  intro x
  obtain ⟨m, hm⟩ := x
  have hm' := hm
  unfold BlowupChartData.chartRing at hm'
  induction hm' using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨q, hq, rfl⟩
    · have e : (⟨y, hm⟩ : c.chartRing) = c.radicalInChart := Subtype.ext (Set.mem_singleton_iff.mp hy)
      rw [e, hE_s]
    · have hg : c.toAdjoinRadicalAway q.1 * c.radicalInv ^ q.2 ∈ c.chartRing := ι_mul_radicalInv_pow_mem_of_generator c q.1 q.2 hq
      have e : (⟨_, hm⟩ : c.chartRing) = ⟨_, hg⟩ := Subtype.ext
        (show c.toAdjoinRadicalAway q.1 * c.radicalZpow (-(q.2 : ℤ)) = c.toAdjoinRadicalAway q.1 * c.radicalInv ^ q.2 by rw [radicalZpow_neg_natCast])
      rw [e, hgen]
  | algebraMap a =>
    have e : (⟨_, hm⟩ : c.chartRing) = algebraMap M c.chartRing a := rfl
    rw [e, hM]
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, hm⟩ : c.chartRing) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [e, hadd, ihx hx, ihy hy, add_zero]
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, hm⟩ : c.chartRing) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [e, hmul, ihx hx, ihy hy, mul_zero, mul_zero, add_zero]

theorem ext_of_leibniz_of_algebraMap {B : Type*} [CommRing B] (c : BlowupChartData M r) (φ : c.chartRing →+* B) (E1 E2 : c.chartRing → B)
    (hadd1 : ∀ x y, E1 (x + y) = E1 x + E1 y) (hmul1 : ∀ x y, E1 (x * y) = φ x * E1 y + φ y * E1 x)
    (hadd2 : ∀ x y, E2 (x + y) = E2 x + E2 y) (hmul2 : ∀ x y, E2 (x * y) = φ x * E2 y + φ y * E2 x)
    (hM : ∀ f, E1 (algebraMap M c.chartRing f) = E2 (algebraMap M c.chartRing f)) (hwN : IsUnit ((c.denominator * c.exponent : ℕ) : B))
    (hpos : 1 ≤ c.denominator * c.exponent) (hs : ∀ b : B, φ c.radicalInChart * b = 0 → b = 0) : ∀ x, E1 x = E2 x := by
  intro x
  have := eq_zero_of_leibniz_of_algebraMap c φ (fun y => E1 y - E2 y)
    (fun a b => by simp only [hadd1, hadd2]; ring)
    (fun a b => by simp only [hmul1, hmul2]; ring)
    (fun f => by simp only [hM, sub_self]) hwN hpos hs x
  exact sub_eq_zero.mp this

end Foliation.AllRanks.Resolution.RootExtension
