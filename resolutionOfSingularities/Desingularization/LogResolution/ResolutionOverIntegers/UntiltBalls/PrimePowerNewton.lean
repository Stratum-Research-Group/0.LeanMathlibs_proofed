import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Data.Nat.Choose.Dvd
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation

open Finset

theorem add_pow_prime_eq_add_mul_sum {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (z x : R) :
    (z + x) ^ p = z ^ p + x ^ p + (p : R) *
      ∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : R) * z ^ (p - 1 - k) * x ^ (k + 1) := by
  have hmid : ∀ k ∈ range (p - 1), x ^ (k + 1) * z ^ (p - (k + 1)) * (p.choose (k + 1) : R) =
      (p : R) * (((p.choose (k + 1) / p : ℕ) : R) * z ^ (p - 1 - k) * x ^ (k + 1)) := by
    intro k hk
    have hk' : k + 1 < p := by rw [mem_range] at hk; omega
    have hd : p ∣ p.choose (k + 1) := Nat.Prime.dvd_choose_self hp (Nat.succ_ne_zero k) hk'
    have e1 : (p.choose (k + 1) : R) = (p : R) * ((p.choose (k + 1) / p : ℕ) : R) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hd]
    have e2 : p - (k + 1) = p - 1 - k := by omega
    rw [e1, e2]; ring
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.one_lt.le).symm⟩
  have hsum := sum_congr rfl hmid
  rw [← mul_sum] at hsum
  rw [← hsum, add_comm z x, add_pow, sum_range_succ, hn, sum_range_succ']
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one, one_mul, Nat.choose_self,
    Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero]
  ring

theorem sub_mem_pow_of_monotone_of_succ_sub_mem {R : Type*} [CommRing R] (I : Ideal R) (E : ℕ → ℕ) (hE : Monotone E) (f : ℕ → R)
    (h : ∀ k, f (k + 1) - f k ∈ I ^ E k) : ∀ m n, m ≤ n → f n - f m ∈ I ^ E m := by
  intro m n hmn
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n hmn ih =>
    have e : f (n + 1) - f m = (f (n + 1) - f n) + (f n - f m) := by ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (hE hmn) (h n)) ih

theorem exists_limit_of_isPrecomplete {R : Type*} [CommRing R] (I : Ideal R) (hI : IsPrecomplete I R) (f : ℕ → R)
    (h : ∀ m n, m ≤ n → f n - f m ∈ I ^ m) : ∃ L, ∀ n, f n - L ∈ I ^ n := by
  obtain ⟨L, hL⟩ := hI.prec (f := f) (fun {m n} hmn => by
    rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top, ← neg_sub]
    exact neg_mem (h m n hmn))
  refine ⟨L, fun n => ?_⟩
  have := hL n
  rwa [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top] at this

theorem exists_pow_prime_sub_pow_eq_pow_succ_mul {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (α μ : R) (hμ : (p : R) = α * μ)
    (u v m : R) (j : ℕ) (hj : 1 ≤ j) (h : u - v = α ^ j * m) :
    ∃ m', u ^ p - v ^ p = α ^ (j + 1) * m' := by
  set x := α ^ j * m with hx
  have hu : u = v + x := by rw [← h]; ring
  set S := ∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : R) * v ^ (p - 1 - k) * x ^ k
    with hS
  have hS' : ∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : R) * v ^ (p - 1 - k) *
      x ^ (k + 1) = x * S := by
    rw [hS, mul_sum]; exact sum_congr rfl (fun k _ => by ring)
  have hjp : α ^ (j * p) = α ^ (j + 1) * α ^ (j * p - (j + 1)) := by
    have : 2 ≤ p := hp.two_le
    have : j * 2 ≤ j * p := Nat.mul_le_mul_left j this
    rw [← pow_add]; congr 1; omega
  refine ⟨α ^ (j * p - (j + 1)) * m ^ p + μ * m * S, ?_⟩
  rw [hu, add_pow_prime_eq_add_mul_sum hp, hS', hμ, hx, mul_pow, ← pow_mul, hjp]
  ring

theorem exists_pow_prime_pow_sub_pow_eq_mul {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (α μ : R)
    (hμ : (p : R) = α * μ) (u v m : R) (h : u - v = α * m) :
    ∀ n, ∃ m', u ^ (p ^ n) - v ^ (p ^ n) = α ^ (n + 1) * m' := by
  intro n
  induction n with
  | zero => exact ⟨m, by simpa using h⟩
  | succ n ih =>
    obtain ⟨m', hm'⟩ := ih
    obtain ⟨m'', hm''⟩ := exists_pow_prime_sub_pow_eq_pow_succ_mul hp α μ hμ _ _ m' (n + 1) (by omega) hm'
    refine ⟨m'', ?_⟩
    rw [pow_succ, pow_mul, pow_mul]
    exact hm''

def rescaledCoeff {R : Type*} [CommRing R] (p : ℕ) (z s q ε : R) (i : ℕ) : R :=
  if i = 0 then ε else ((p.choose i / p : ℕ) : R) * q * z ^ (p - i) * s ^ (i - 1)

theorem add_mul_pow_sub_eq_rescaledCoeff_sum {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (z y s q ε W : R)
    (hq : (p : R) = s ^ (p - 1) * q) (hz : z ^ p - y = s ^ p * ε) :
    (z + s * W) ^ p - y = s ^ p * (W ^ p + ∑ i ∈ range p, rescaledCoeff p z s q ε i * W ^ i) := by
  have hS : (p : R) * ∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : R) * z ^ (p - 1 - k) *
      (s * W) ^ (k + 1) = s ^ p * ∑ k ∈ range (p - 1), rescaledCoeff p z s q ε (k + 1) * W ^ (k + 1) := by
    rw [mul_sum, mul_sum]
    refine sum_congr rfl (fun k hk => ?_)
    have hk' : k + 1 < p := by rw [mem_range] at hk; omega
    simp only [rescaledCoeff, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have e2 : p - (k + 1) = p - 1 - k := by omega
    have e3 : s ^ (p - 1) * s ^ (k + 1) = s ^ p * s ^ k := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    rw [hq, e2, mul_pow]
    linear_combination (((p.choose (k + 1) / p : ℕ) : R) * z ^ (p - 1 - k) * q * W ^ (k + 1)) * e3
  have hsplit : ∑ i ∈ range p, rescaledCoeff p z s q ε i * W ^ i =
      ∑ k ∈ range (p - 1), rescaledCoeff p z s q ε (k + 1) * W ^ (k + 1) + ε := by
    rw [show range p = range (p - 1 + 1) by rw [Nat.sub_add_cancel hp.one_lt.le], sum_range_succ']
    simp [rescaledCoeff]
  rw [add_pow_prime_eq_add_mul_sum hp, hsplit]
  linear_combination hz + hS

theorem exists_newton_step_of_pow_sub_eq {R : Type*} [CommRing R] {p : ℕ} (hp : p.Prime) (z y yi e T α c1 c2 ν : R)
    (hy : y * yi = 1) (hz : z ^ p - y = p * T * e) (h1 : T = α * c1)
    (h2 : T ^ (p - 1) = α ^ 2 * c2) (hν : α = p * ν) :
    ∃ e', (z + T * (-(e * yi * z))) ^ p - y = p * (T * α) * e' := by
  obtain ⟨s, hs⟩ : ∃ s, s = -(e * yi * z) := ⟨_, rfl⟩
  rw [← hs]
  set S2 := ∑ k ∈ range (p - 2), ((p.choose (k + 1 + 1) / p : ℕ) : R) *
    z ^ (p - 1 - (k + 1)) * (T * s) ^ k with hS2
  have hsum : ∑ k ∈ range (p - 1), ((p.choose (k + 1) / p : ℕ) : R) * z ^ (p - 1 - k) *
      (T * s) ^ (k + 1) = z ^ (p - 1) * (T * s) + (T * s) ^ 2 * S2 := by
    have h2p : 2 ≤ p := hp.two_le
    rw [show range (p - 1) = range (p - 2 + 1) by congr 1; omega, sum_range_succ']
    have h0 : ((p.choose (0 + 1) / p : ℕ) : R) = 1 := by
      rw [zero_add, Nat.choose_one_right, Nat.div_self hp.pos, Nat.cast_one]
    rw [h0, hS2, mul_sum, add_comm]
    congr 1
    · simp
    · exact sum_congr rfl (fun k _ => by ring)
  have hexp := add_pow_prime_eq_add_mul_sum hp z (T * s)
  rw [hsum] at hexp
  have hTp : T ^ p = T * T ^ (p - 1) := by
    rw [← pow_succ']; congr 1; have := hp.one_lt; omega
  have hzp : z ^ p = z ^ (p - 1) * z := by
    rw [← pow_succ]; congr 1; have := hp.one_lt; omega
  refine ⟨ν * c2 * s ^ p + c1 * s ^ 2 * S2 - p * c1 * e ^ 2 * yi, ?_⟩
  rw [hexp]
  linear_combination (s ^ p) * hTp + (T * s ^ p) * h2 + (T * α * c2 * s ^ p) * hν +
    ((p : R) * T * s ^ 2 * S2 - (p : R) ^ 2 * T * e ^ 2 * yi) * h1 +
    ((p : R) * T * e * yi) * hzp + (1 - (p : R) * T * e * yi) * hz + (-((p : R) * T * e)) * hy +
    ((p : R) * z ^ (p - 1) * T) * hs

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PthRootApproximation
