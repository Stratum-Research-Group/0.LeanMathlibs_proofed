import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentLocalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] (R : Subalgebra k K') (v : K' → WithTop ℤ)
  (hmul : ∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g))
  (htop : ∀ f ∈ R, v f = ⊤ ↔ f = 0) (hnn : ∀ f ∈ R, 0 ≤ v f)

include hmul htop in
theorem v_one : v 1 = 0 := by
  have h1 : v 1 = v 1 + v 1 := by
    have := (hmul 1 R.one_mem 1 R.one_mem).1; rwa [mul_one] at this
  have hne : v 1 ≠ ⊤ := fun h => one_ne_zero ((htop 1 R.one_mem).1 h)
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hc] at h1 ⊢
  norm_cast at h1 ⊢
  omega

include hmul htop in
theorem v_pow {y : K'} (hy : y ∈ R) (m : ℕ) : v (y ^ m) = m • v y := by
  induction m with
  | zero => rw [pow_zero, zero_smul]; exact v_one R v hmul htop
  | succ m ih => rw [pow_succ, (hmul _ (R.pow_mem hy m) _ hy).1, ih, succ_nsmul]

include hmul htop hnn in
theorem v_neg {y : K'} (hy : y ∈ R) : v (-y) = v y := by
  have hm1 : (-1 : K') ∈ R := R.neg_mem R.one_mem
  have hw : v (-1) = 0 := by
    have h1 := (hmul _ hm1 _ hm1).1
    rw [neg_one_mul, neg_neg, v_one R v hmul htop] at h1
    have hne : v (-1) ≠ ⊤ := fun h => (neg_ne_zero.mpr one_ne_zero) ((htop _ hm1).1 h)
    obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.mp hne
    have h0 := hnn _ hm1
    rw [← hc] at h1 h0 ⊢
    norm_cast at h1 h0 ⊢
    omega
  rw [← neg_one_mul, (hmul _ hm1 _ hy).1, hw, zero_add]

include hmul htop hnn in
theorem v_le_v_mul_of_isIntegral {x E : K'} (hE : E ∈ R) (hEx : E * x ∈ R) (hx : IsIntegral R x) : v E ≤ v (E * x) := by
  by_contra hlt
  push_neg at hlt
  set f := E * x with hf
  have hf0 : f ≠ 0 := by
    intro h
    rw [h, (htop 0 R.zero_mem).2 rfl] at hlt
    exact not_top_lt hlt
  obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp ((htop f hEx).not.mpr hf0)
  have hE0 : E ≠ 0 := by intro h; apply hf0; rw [hf, h, zero_mul]
  obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp ((htop E hE).not.mpr hE0)
  have hab : a < b := by rw [← ha, ← hb] at hlt; exact_mod_cast hlt
  obtain ⟨P, hPm, hP⟩ := hx
  set n := P.natDegree with hn
  have hsum : ∑ i ∈ Finset.range n, ((P.coeff i : R) : K') * E ^ (n - i) * f ^ i + f ^ n = 0 := by
    have h0 := hP
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, map_one, one_mul] at h0
    have h2 := congrArg (· * E ^ n) h0
    simp only [zero_mul, add_mul, Finset.sum_mul] at h2
    rw [← h2]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      have hi' : i ≤ n := (Finset.mem_range.mp hi).le
      rw [hf, mul_pow]
      have hc1 : (algebraMap R K') (P.coeff i) = ((P.coeff i : R) : K') := rfl
      rw [hc1]
      calc ((P.coeff i : R) : K') * E ^ (n - i) * (E ^ i * x ^ i)
          = ((P.coeff i : R) : K') * x ^ i * (E ^ (n - i) * E ^ i) := by ring
        _ = ((P.coeff i : R) : K') * x ^ i * E ^ n := by rw [← pow_add, Nat.sub_add_cancel hi']
    · rw [hf, mul_pow, mul_comm]
  let G : K' → Prop := fun y => y ∈ R ∧ (((n : ℤ) * a : ℤ) : WithTop ℤ) < v y
  have hG : G (∑ i ∈ Finset.range n, ((P.coeff i : R) : K') * E ^ (n - i) * f ^ i) := by
    refine Finset.sum_induction _ G ?_ ?_ ?_
    · rintro y z ⟨hy, hy'⟩ ⟨hz, hz'⟩
      exact ⟨R.add_mem hy hz, lt_of_lt_of_le (lt_min hy' hz') (hmul y hy z hz).2⟩
    · refine ⟨R.zero_mem, ?_⟩
      rw [(htop 0 R.zero_mem).2 rfl]; exact WithTop.coe_lt_top _
    · intro i hi
      have hi' : i < n := Finset.mem_range.mp hi
      have hc : ((P.coeff i : R) : K') ∈ R := (P.coeff i).2
      have hEp := R.pow_mem hE (n - i)
      have hfp := R.pow_mem hEx i
      refine ⟨R.mul_mem (R.mul_mem hc hEp) hfp, ?_⟩
      rw [(hmul _ (R.mul_mem hc hEp) _ hfp).1, (hmul _ hc _ hEp).1, v_pow R v hmul htop hE,
        v_pow R v hmul htop hEx, ← ha, ← hb]
      have hcv := hnn _ hc
      have key : (((n : ℤ) * a : ℤ) : WithTop ℤ) < (((n - i : ℕ) : ℤ) * b + (i : ℤ) * a : ℤ) := by
        have : ((n - i : ℕ) : ℤ) ≥ 1 := by omega
        have h3 : ((n - i : ℕ) : ℤ) + i = n := by omega
        have h4 : ((n - i : ℕ) : ℤ) * b + (i : ℤ) * a - (n : ℤ) * a = ((n - i : ℕ) : ℤ) * (b - a) := by
          rw [← h3]; ring
        have h5 : 0 < ((n - i : ℕ) : ℤ) * (b - a) := mul_pos (by omega) (by omega)
        exact_mod_cast (by linarith)
      refine lt_of_lt_of_le key ?_
      rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, add_assoc]
      have e1 : (((n - i : ℕ) : ℤ) * b + (i : ℤ) * a : ℤ) = (n - i) • b + i • a := by
        simp [nsmul_eq_mul]
      rw [e1, WithTop.coe_add]
      exact le_add_of_nonneg_left hcv
  have hfn : f ^ n = -(∑ i ∈ Finset.range n, ((P.coeff i : R) : K') * E ^ (n - i) * f ^ i) :=
    eq_neg_of_add_eq_zero_right hsum
  have hv := v_pow R v hmul htop hEx n
  rw [hfn, v_neg R v hmul htop hnn hG.1, ← ha, ← WithTop.coe_nsmul, nsmul_eq_mul] at hv
  have := hG.2
  rw [hv] at this
  exact lt_irrefl _ this

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization
