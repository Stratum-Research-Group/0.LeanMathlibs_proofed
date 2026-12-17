import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem unitMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : unitMonomial e (a + b) = unitMonomial e a * unitMonomial e b := by
  unfold unitMonomial
  simp [zpow_add, Finset.prod_mul_distrib]

theorem unitMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : unitMonomial e 0 = 1 := by
  simp [unitMonomial]

theorem unitMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : unitMonomial e a ≠ 0 := by
  unfold unitMonomial
  exact Units.ne_zero _

theorem unitMonomial_nsmul {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (m : ℕ) : unitMonomial e (m • a) = unitMonomial e a ^ m := by
  unfold unitMonomial
  rw [← Units.val_pow_eq_pow_val, ← Finset.prod_pow]
  congr 2
  ext i
  simp only [Pi.smul_apply]
  rw [← zpow_natCast, ← zpow_mul, mul_comm]
  simp

theorem unitMonomial_sum_nsmul {r s : ℕ} (e : Fin r → Kˣ) (z : Fin s → ℕ) (ε : Fin s → Fin r → ℤ) :
    unitMonomial e (∑ j, z j • ε j) = ∏ j, unitMonomial e (ε j) ^ z j := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simp [unitMonomial_zero]
  | insert j t hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj, unitMonomial_add, unitMonomial_nsmul, ih]

theorem prod_pow_mem_pow_sum {R : Subalgebra k K} (P : Submodule R K) {s : ℕ} (x : Fin s → K) (z : Fin s → ℕ)
    (hx : ∀ j, x j ∈ P) : ∏ j, x j ^ z j ∈ P ^ (∑ j, z j) := by
  induction (Finset.univ : Finset (Fin s)) using Finset.induction_on with
  | empty => simpa using Submodule.mem_one.2 ⟨1, map_one _⟩
  | insert j t hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, pow_add]
    exact Submodule.mul_mem_mul (Submodule.pow_mem_pow P (hx j) (z j)) ih

section
variable {R : Subalgebra k K} {v : K → WithTop ℤ}
  (hv : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g))
  (hv0 : ∀ f ∈ R, v f = ⊤ ↔ f = 0)
include hv hv0

theorem valuation_one : v 1 = 0 := by
  have h := (hv 1 R.one_mem 1 R.one_mem).1
  rw [mul_one] at h
  have hne : v 1 ≠ ⊤ := fun h' => one_ne_zero ((hv0 1 R.one_mem).1 h')
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← ht] at h ⊢
  have : t = t + t := by exact_mod_cast h
  norm_cast
  omega

theorem valuation_neg {x : K} (hx : x ∈ R) : v (-x) = v x := by
  have hm1 : (-1 : K) ∈ R := R.neg_mem R.one_mem
  have h := (hv (-1) hm1 (-1) hm1).1
  rw [neg_one_mul, neg_neg, valuation_one hv hv0] at h
  have hne : v (-1) ≠ ⊤ := fun h' => by
    have := (hv0 (-1) hm1).1 h'
    simp at this
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← ht] at h
  have ht0 : t = 0 := by
    have : (0 : ℤ) = t + t := by exact_mod_cast h
    omega
  have h2 := (hv (-1) hm1 x hx).1
  rw [neg_one_mul, ← ht, ht0] at h2
  simpa using h2

theorem valuation_pow {x : K} (hx : x ∈ R) {m : ℤ} (hm : v x = m) (i : ℕ) : v (x ^ i) = ((i * m : ℤ) : WithTop ℤ) := by
  induction i with
  | zero => simp [valuation_one hv hv0]
  | succ i ih =>
    rw [pow_succ, (hv _ (pow_mem hx i) x hx).1, ih, hm, ← WithTop.coe_add]
    congr 1
    push_cast
    ring

theorem sum_mem_and_le_valuation_sum {ι : Type*} (D : WithTop ℤ) (s : Finset ι) (t : ι → K) (ht : ∀ i ∈ s, t i ∈ R ∧ D ≤ v (t i)) :
    (∑ i ∈ s, t i) ∈ R ∧ D ≤ v (∑ i ∈ s, t i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨R.zero_mem, by rw [(hv0 0 R.zero_mem).2 rfl]; exact le_top⟩
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    obtain ⟨h1, h2⟩ := ht j (Finset.mem_insert_self j s)
    obtain ⟨h3, h4⟩ := ih fun i hi => ht i (Finset.mem_insert_of_mem hi)
    exact ⟨R.add_mem h1 h3, le_trans (le_min h2 h4) (hv _ h1 _ h3).2⟩

end
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {R : Subalgebra k K} {v : K → WithTop ℤ}
  (hv : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g))
  (hv0 : ∀ f ∈ R, v f = ⊤ ↔ f = 0) (hvR : ∀ x ∈ R, 0 ≤ v x)
include hv hv0 hvR

def valuationGeSubmodule (c : ℤ) : Submodule R K where
  carrier := {x | x ∈ R ∧ (c : WithTop ℤ) ≤ v x}
  add_mem' := fun {a b} ha hb => ⟨R.add_mem ha.1 hb.1, le_trans (le_min ha.2 hb.2) (hv a ha.1 b hb.1).2⟩
  zero_mem' := ⟨R.zero_mem, by rw [(hv0 0 R.zero_mem).2 rfl]; exact le_top⟩
  smul_mem' := fun c' x hx => by
    have e : (c' • x : K) = (c' : K) * x := rfl
    refine ⟨?_, ?_⟩
    · rw [e]; exact R.mul_mem c'.2 hx.1
    · rw [e, (hv _ c'.2 _ hx.1).1]
      calc (c : WithTop ℤ) = 0 + (c : WithTop ℤ) := by simp
        _ ≤ v c' + v x := add_le_add (hvR _ c'.2) hx.2

theorem span_pow_le_valuationGeSubmodule {S : Set K} (B : ℤ) (hS : ∀ x ∈ S, x ∈ R ∧ (B : WithTop ℤ) ≤ v x) (i : ℕ) :
    Submodule.span R (spanIn R S) ^ i ≤ valuationGeSubmodule hv hv0 hvR (i * B) := by
  have hsp : Submodule.span R (spanIn R S) = Submodule.span R S := by
    unfold spanIn
    exact Submodule.span_eq _
  rw [hsp]
  induction i with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 hx
    exact ⟨y.2, by simpa using hvR _ y.2⟩
  | succ i ih =>
    rw [pow_succ]
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    have hb' : b ∈ valuationGeSubmodule hv hv0 hvR B := by
      refine (Submodule.span_le.2 fun x hx => ?_) hb
      exact hS x hx
    obtain ⟨ha1, ha2⟩ := ih ha
    obtain ⟨hb1, hb2⟩ := hb'
    refine ⟨R.mul_mem ha1 hb1, ?_⟩
    rw [(hv _ ha1 _ hb1).1]
    have e2 : ((i + 1 : ℕ) : ℤ) * B = (i : ℤ) * B + B := by push_cast; ring
    rw [e2, WithTop.coe_add]
    exact add_le_add ha2 hb2

theorem le_valuation_of_mem_idealIntegralClosure {S : Set K} (B : ℤ) (hS : ∀ x ∈ S, x ∈ R ∧ (B : WithTop ℤ) ≤ v x)
    {f : K} (hfR : f ∈ R) (hf : f ∈ idealIntegralClosure R (spanIn R S)) : (B : WithTop ℤ) ≤ v f := by
  obtain ⟨n, c, _, hc, he⟩ := hf
  by_contra hlt
  rw [not_le] at hlt
  have hne : v f ≠ ⊤ := fun h => by rw [h] at hlt; exact not_top_lt hlt
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.1 hne
  rw [← hm] at hlt
  have hmB : m < B := by exact_mod_cast hlt
  have hterm : ∀ i ∈ Finset.range n, c (n - i) * f ^ i ∈ R ∧
      (((n * m + 1 : ℤ)) : WithTop ℤ) ≤ v (c (n - i) * f ^ i) := by
    intro i hi
    have hi' := Finset.mem_range.1 hi
    obtain ⟨hc1, hc2⟩ := span_pow_le_valuationGeSubmodule hv hv0 hvR B hS (n - i) (hc (n - i))
    refine ⟨R.mul_mem hc1 (pow_mem hfR i), ?_⟩
    rw [(hv _ hc1 _ (pow_mem hfR i)).1, valuation_pow hv hv0 hfR hm.symm i]
    refine le_trans ?_ (add_le_add hc2 le_rfl)
    rw [← WithTop.coe_add]
    norm_cast
    have h1 : ((n - i : ℕ) : ℤ) = (n : ℤ) - i := by push_cast [Nat.cast_sub hi'.le]; ring
    rw [h1]
    have h2 : (1 : ℤ) ≤ (n : ℤ) - i := by omega
    nlinarith
  obtain ⟨hs1, hs2⟩ := sum_mem_and_le_valuation_sum hv hv0 _ _ _ hterm
  have hfn : f ^ n = -(∑ i ∈ Finset.range n, c (n - i) * f ^ i) := eq_neg_of_add_eq_zero_left he
  have := congrArg v hfn
  rw [valuation_neg hv hv0 hs1, valuation_pow hv hv0 hfR hm.symm n] at this
  rw [← this] at hs2
  have : (n : ℤ) * m + 1 ≤ n * m := by exact_mod_cast hs2
  omega

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.IntegralClosureExponents
