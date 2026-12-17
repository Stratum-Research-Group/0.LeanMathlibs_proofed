import Mathlib

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowerDivisibility

theorem mem_of_forall_exists_pow_dvd_sub {r : ℕ} (H : AddSubgroup (Fin r → ℤ))
    (hsat : ∀ (x : Fin r → ℤ) (N : ℕ), 0 < N → N • x ∈ H → x ∈ H) {p : ℕ} (hp : 1 < p) (a : Fin r → ℤ)
    (h : ∀ n : ℕ, ∃ g ∈ H, ∀ i, ((p ^ n : ℕ) : ℤ) ∣ g i - a i) : a ∈ H := by
  let M := (Fin r → ℤ) ⧸ H
  have htf : ∀ (c : ℤ) (z : M), c ≠ 0 → c • z = 0 → z = 0 := by
    intro c z hc hz
    induction z using QuotientAddGroup.induction_on with
    | H x =>
      rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff] at hz
      rw [QuotientAddGroup.eq_zero_iff]
      rcases lt_or_gt_of_ne hc with hneg | hpos
      · refine hsat x c.natAbs (by omega) ?_
        have : (c.natAbs : ℤ) = -c := by omega
        rw [← natCast_zsmul, this, neg_smul]; exact H.neg_mem hz
      · refine hsat x c.natAbs (by omega) ?_
        have : (c.natAbs : ℤ) = c := by omega
        rw [← natCast_zsmul, this]; exact hz
  haveI : Module.IsTorsionFree ℤ M := ⟨fun c hc x y hxy => by
    have hc0 : c ≠ 0 := hc.ne_zero
    have : c • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 (htf c _ hc0 this)⟩
  haveI : Module.Finite ℤ M := Module.Finite.quotient ℤ H.toIntSubmodule
  let b := Module.Free.chooseBasis ℤ M
  suffices hz : (QuotientAddGroup.mk a : M) = 0 from (QuotientAddGroup.eq_zero_iff a).1 hz
  refine b.repr.injective (Finsupp.ext fun i => ?_)
  rw [map_zero, Finsupp.zero_apply]
  set cc := b.repr (QuotientAddGroup.mk a : M) i
  obtain ⟨g, hg, hdiv⟩ := h cc.natAbs
  set q : ℤ := ((p ^ cc.natAbs : ℕ) : ℤ)
  have hq0 : q ≠ 0 := by simp [q]; omega
  let v : Fin r → ℤ := fun j => (a j - g j) / q
  have hv : a = g + q • v := by
    funext j
    simp only [v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have := hdiv j
    rw [Int.mul_ediv_cancel' (by rw [← dvd_neg, neg_sub]; exact this)]; ring
  have hmk : (QuotientAddGroup.mk a : M) = q • (QuotientAddGroup.mk v : M) := by
    rw [hv, QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff g).2 hg, zero_add,
      QuotientAddGroup.mk_zsmul]
  have hd : q ∣ cc := by
    refine ⟨b.repr (QuotientAddGroup.mk v : M) i, ?_⟩
    simp only [cc]; rw [hmk, map_zsmul, Finsupp.smul_apply, smul_eq_mul]
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_
  simp only [q, Int.natAbs_natCast]
  exact Nat.lt_pow_self hp

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.PowerDivisibility
