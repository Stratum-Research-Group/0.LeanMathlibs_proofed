import Mathlib.RingTheory.WittVector.Identities
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Domain
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

open WittVector

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R] [CharP R p]

variable (p R) in
noncomputable def verschiebungIdeal (n : ℕ) : Ideal (WittVector p R) := RingHom.ker (WittVector.truncate (p := p) (R := R) n)

theorem mem_verschiebungIdeal_iff {n : ℕ} {x : WittVector p R} : x ∈ verschiebungIdeal p R n ↔ ∀ i < n, x.coeff i = 0 :=
  WittVector.mem_ker_truncate n x

theorem sub_mem_verschiebungIdeal_iff {n : ℕ} {x y : WittVector p R} :
    x - y ∈ verschiebungIdeal p R n ↔ ∀ i < n, x.coeff i = y.coeff i := by
  rw [verschiebungIdeal, RingHom.sub_mem_ker_iff, TruncatedWittVector.ext_iff]
  constructor
  · intro h i hi
    have := h ⟨i, hi⟩
    simpa using this
  · intro h i
    simpa using h i.1 i.2

theorem verschiebungIdeal_le_of_le {m n : ℕ} (h : m ≤ n) : verschiebungIdeal p R n ≤ verschiebungIdeal p R m := by
  intro x hx
  rw [mem_verschiebungIdeal_iff] at hx ⊢
  exact fun i hi => hx i (lt_of_lt_of_le hi h)

theorem eq_of_forall_sub_mem_verschiebungIdeal {x y : WittVector p R} (h : ∀ n, x - y ∈ verschiebungIdeal p R n) : x = y := by
  ext i
  exact sub_mem_verschiebungIdeal_iff.1 (h (i + 1)) i (Nat.lt_succ_self i)

theorem mul_p_mem_verschiebungIdeal_succ {n : ℕ} {x : WittVector p R} (hx : x ∈ verschiebungIdeal p R n) : x * p ∈ verschiebungIdeal p R (n + 1) := by
  rw [mem_verschiebungIdeal_iff] at hx ⊢
  intro i hi
  cases i with
  | zero => exact mul_charP_coeff_zero (p := p) x
  | succ i =>
    rw [mul_charP_coeff_succ, hx i (by omega)]
    exact zero_pow hp.out.ne_zero

theorem mul_p_pow_mem_verschiebungIdeal_add {n : ℕ} {x : WittVector p R} (hx : x ∈ verschiebungIdeal p R n) (k : ℕ) :
    x * (p : WittVector p R) ^ k ∈ verschiebungIdeal p R (n + k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    exact mul_p_mem_verschiebungIdeal_succ ih

theorem mul_p_pow_mem_verschiebungIdeal (x : WittVector p R) (k : ℕ) : x * (p : WittVector p R) ^ k ∈ verschiebungIdeal p R k := by
  have := mul_p_pow_mem_verschiebungIdeal_add (n := 0) (x := x) (by rw [mem_verschiebungIdeal_iff]; intro i hi; omega) k
  simpa using this

theorem mem_verschiebungIdeal_of_mul_p_mem_succ [IsReduced R] {n : ℕ} {x : WittVector p R} (hx : x * p ∈ verschiebungIdeal p R (n + 1)) :
    x ∈ verschiebungIdeal p R n := by
  rw [mem_verschiebungIdeal_iff] at hx ⊢
  intro i hi
  have := hx (i + 1) (by omega)
  rw [mul_charP_coeff_succ] at this
  exact IsReduced.eq_zero _ ⟨p, this⟩

theorem mul_mem_verschiebungIdeal_add {a b : ℕ} {x y : WittVector p R} (hx : x ∈ verschiebungIdeal p R a) (hy : y ∈ verschiebungIdeal p R b) :
    x * y ∈ verschiebungIdeal p R (a + b) := by
  rw [mem_verschiebungIdeal_iff] at hx hy
  rw [eq_iterate_verschiebung hx, eq_iterate_verschiebung hy, iterate_verschiebung_mul, mem_verschiebungIdeal_iff]
  intro i hi
  exact iterate_verschiebung_coeff_eq_zero _ hi

theorem pow_p_sub_pow_p_mem_verschiebungIdeal_succ {r : ℕ} (hr : 1 ≤ r) {x y : WittVector p R} (h : x - y ∈ verschiebungIdeal p R r) :
    x ^ p - y ^ p ∈ verschiebungIdeal p R (r + 1) := by
  set d := x - y with hd
  have hx : x = d + y := by rw [hd]; ring
  rw [hx, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    add_sub_cancel_right]
  refine Ideal.sum_mem _ (fun m hm => ?_)
  have hm' : m < p := Finset.mem_range.1 hm
  by_cases hlt : m + 1 < p
  · obtain ⟨c, hc⟩ := Nat.Prime.dvd_choose_self hp.out (Nat.succ_ne_zero m) hlt
    rw [hc, Nat.cast_mul]
    have : d ^ (m + 1) * y ^ (p - (m + 1)) * ((p : WittVector p R) * (c : WittVector p R)) =
        (d * (d ^ m * y ^ (p - (m + 1)) * c)) * p := by ring
    rw [this]
    exact mul_p_mem_verschiebungIdeal_succ (Ideal.mul_mem_right _ _ h)
  · have hmp : m + 1 = p := by omega
    rw [hmp]
    have hp1 : d ^ p = d * d ^ (p - 1) := by
      rw [← pow_succ']; congr 1; have := hp.out.one_lt; omega
    rw [hp1]
    have h1 : d ^ (p - 1) ∈ verschiebungIdeal p R 1 :=
      Ideal.pow_mem_of_mem _ (verschiebungIdeal_le_of_le hr h) _ (by have := hp.out.one_lt; omega)
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (mul_mem_verschiebungIdeal_add h h1))

theorem pow_p_pow_sub_mem_verschiebungIdeal_add {r : ℕ} (hr : 1 ≤ r) {x y : WittVector p R} (h : x - y ∈ verschiebungIdeal p R r) (m : ℕ) :
    x ^ p ^ m - y ^ p ^ m ∈ verschiebungIdeal p R (r + m) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [pow_succ, pow_mul, pow_mul, ← add_assoc]
    exact pow_p_sub_pow_p_mem_verschiebungIdeal_succ (by omega) ih

theorem frobenius_teichmuller_eq_teichmuller_pow (c : R) :
    frobenius (teichmuller p c) = teichmuller p (c ^ p) := by
  ext n
  rw [coeff_frobenius_charP]
  cases n with
  | zero => rw [teichmuller_coeff_zero, teichmuller_coeff_zero]
  | succ n =>
    rw [teichmuller_coeff_pos p c (n + 1) (Nat.succ_pos n),
      teichmuller_coeff_pos p (c ^ p) (n + 1) (Nat.succ_pos n)]
    exact zero_pow hp.out.ne_zero

theorem sub_teichmuller_coeff_zero_mem_verschiebungIdeal_one (x : WittVector p R) : x - teichmuller p (x.coeff 0) ∈ verschiebungIdeal p R 1 := by
  rw [sub_mem_verschiebungIdeal_iff]
  intro i hi
  obtain rfl : i = 0 := by omega
  rw [teichmuller_coeff_zero]

theorem constantCoeff_frobenius (x : WittVector p R) :
    constantCoeff (frobenius x) = constantCoeff x ^ p := by
  simp [constantCoeff_apply, coeff_frobenius_charP]

def subringAddIdeal {S : Type*} [CommRing S] (B : Subring S) (I : Ideal S) : Subring S where
  carrier := {x | ∃ b ∈ B, x - b ∈ I}
  mul_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a * b, B.mul_mem ha hb, ?_⟩
    have : x * y - a * b = x * (y - b) + (x - a) * b := by ring
    rw [this]
    exact I.add_mem (I.mul_mem_left _ hyb) (I.mul_mem_right _ hxa)
  one_mem' := ⟨1, B.one_mem, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hxa⟩ ⟨b, hb, hyb⟩
    refine ⟨a + b, B.add_mem ha hb, ?_⟩
    have : x + y - (a + b) = (x - a) + (y - b) := by ring
    rw [this]
    exact I.add_mem hxa hyb
  zero_mem' := ⟨0, B.zero_mem, by simp⟩
  neg_mem' := by
    rintro x ⟨a, ha, hxa⟩
    refine ⟨-a, B.neg_mem ha, ?_⟩
    have : -x - -a = -(x - a) := by ring
    rw [this]
    exact I.neg_mem hxa

theorem le_subringAddIdeal {S : Type*} [CommRing S] (B : Subring S) (I : Ideal S) : B ≤ subringAddIdeal B I :=
  fun x hx => ⟨x, hx, by simp⟩

theorem exists_sub_mem_verschiebungIdeal_of_cauchy (f : ℕ → WittVector p R) (hf : ∀ n m, n ≤ m → f m - f n ∈ verschiebungIdeal p R (n + 1)) :
    ∃ L : WittVector p R, ∀ n, L - f n ∈ verschiebungIdeal p R (n + 1) := by
  refine ⟨WittVector.mk p (fun i => (f i).coeff i), fun n => ?_⟩
  rw [sub_mem_verschiebungIdeal_iff]
  intro i hi
  rw [coeff_mk]
  exact ((sub_mem_verschiebungIdeal_iff.1 (hf i n (by omega))) i (Nat.lt_succ_self i)).symm

theorem sub_mem_verschiebungIdeal_of_le_of_succ (f : ℕ → WittVector p R) (hf : ∀ n, f (n + 1) - f n ∈ verschiebungIdeal p R (n + 1)) :
    ∀ n m, n ≤ m → f m - f n ∈ verschiebungIdeal p R (n + 1) := by
  intro n m hnm
  induction m, hnm using Nat.le_induction with
  | base => simp
  | succ m hnm ih =>
    have : f (m + 1) - f n = (f (m + 1) - f m) + (f m - f n) := by ring
    rw [this]
    exact Ideal.add_mem _ (verschiebungIdeal_le_of_le (by omega) (hf m)) ih

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FrobeniusTeichmullerSubring
