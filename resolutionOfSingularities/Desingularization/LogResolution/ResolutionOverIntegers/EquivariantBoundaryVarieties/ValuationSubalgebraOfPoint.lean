import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorUnit
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

def valuationSubalgebra (w : LocalSeminorm k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul _ ha _ hb]; nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, (w.add _ ha _ hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem toFun_zero (w : LocalSeminorm k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_pow (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_neg_one (w : LocalSeminorm k K) : w.v (-1) = 1 := by
  have h := w.mul (-1) (neg_mem w.R.one_mem) (-1) (neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h
  nlinarith [w.nonneg (-1)]

theorem toFun_neg (w : LocalSeminorm k K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [neg_eq_neg_one_mul, w.mul _ (neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem sum_mem_and_toFun_sum_le (w : LocalSeminorm k K) {ι : Type*} (s : Finset ι) (f : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ t) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 := h a (Finset.mem_insert_self a s)
      have h2 := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
      exact ⟨add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem toFun_le_one_of_isIntegral (w : LocalSeminorm k K) {C : Subalgebra k K} (hC : C ≤ w.R) (h1 : ∀ c ∈ C, w.v c ≤ 1)
    {x : K} (hx : x ∈ w.R) (hi : IsIntegral C x) : w.v x ≤ 1 := by
  obtain ⟨p, hm, hp⟩ := hi
  by_contra hlt
  rw [not_le] at hlt
  set n := p.natDegree with hn
  have hsum := hm.as_sum
  rw [hsum] at hp
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_finsetSum, eval₂_mul, eval₂_C] at hp
  have hxn : x ^ n = -∑ i ∈ Finset.range n, algebraMap C K (p.coeff i) * x ^ i :=
    eq_neg_of_add_eq_zero_left hp
  have hge : 1 ≤ w.v x := hlt.le
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · rw [h0, pow_zero, Finset.range_zero, Finset.sum_empty, neg_zero] at hxn
    exact one_ne_zero hxn
  have hb := sum_mem_and_toFun_sum_le w (Finset.range n) (fun i => algebraMap C K (p.coeff i) * x ^ i)
    (pow_nonneg (w.nonneg x) (n - 1)) (fun i hi => by
      have hc : (algebraMap C K (p.coeff i)) ∈ w.R := hC (p.coeff i).2
      refine ⟨mul_mem hc (pow_mem hx i), ?_⟩
      rw [w.mul _ hc _ (pow_mem hx i), toFun_pow w hx]
      have hi' : i ≤ n - 1 := by have := Finset.mem_range.1 hi; omega
      calc w.v (algebraMap C K (p.coeff i)) * w.v x ^ i ≤ 1 * w.v x ^ i :=
            mul_le_mul_of_nonneg_right (h1 _ (p.coeff i).2) (pow_nonneg (w.nonneg x) i)
        _ = w.v x ^ i := one_mul _
        _ ≤ w.v x ^ (n - 1) := pow_le_pow_right₀ hge hi')
  have : w.v (x ^ n) ≤ w.v x ^ (n - 1) := by rw [hxn, toFun_neg w hb.1]; exact hb.2
  rw [toFun_pow w hx] at this
  have h2 : w.v x ^ n = w.v x * w.v x ^ (n - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [h2] at this
  have hpos' : 0 < w.v x ^ (n - 1) := pow_pos (by linarith) _
  nlinarith

theorem normalization_le_of_le {C R : Subalgebra k K} (hCR : C ≤ R) (hR : ∀ x : K, IsIntegral R x → x ∈ R) :
    normalization C ≤ R := by
  apply Algebra.adjoin_le
  rintro x ⟨p, hm, hp⟩
  apply hR
  refine ⟨p.map (Subalgebra.inclusion hCR).toRingHom, hm.map _, ?_⟩
  rw [eval₂_map]; exact hp

theorem normalization_le_valuationSubalgebra (w : LocalSeminorm k K) {C : Subalgebra k K} (hC : C ≤ w.R) (h1 : ∀ c ∈ C, w.v c ≤ 1)
    (hR : ∀ x : K, IsIntegral w.R x → x ∈ w.R) : normalization C ≤ valuationSubalgebra w := by
  apply Algebra.adjoin_le
  intro x hx
  have hxR : x ∈ w.R := normalization_le_of_le hC hR (Algebra.subset_adjoin hx)
  exact ⟨hxR, toFun_le_one_of_isIntegral w hC h1 hxR hx⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.RadiusTorsor
