import LargeCharacteristic.LimitLemma.ProjectedData
import LargeCharacteristic.PowerSeriesComplete

noncomputable section

namespace LargeCharacteristic

namespace WeierstrassOrderOne

open MvPowerSeries IsLocalRing

theorem finSuccEquiv_tailEmb {R : Type*} [CommRing R] (n : ℕ) (a : MvPowerSeries (Fin n) R) :
    MvPowerSeries.finSuccEquiv R n (LimitLemma.tailEmb R n a) = PowerSeries.C a := by
  ext m x
  rw [coeff_coeff_finSuccEquiv, PowerSeries.coeff_C]
  by_cases hm : m = 0
  · subst hm
    rw [if_pos rfl]
    have h : Finsupp.cons 0 x = Finsupp.embDomain ⟨Fin.succ, Fin.succ_injective n⟩ x := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rw [Finsupp.cons_zero, Finsupp.embDomain_of_notMem_range]
        simp
      · rw [Finsupp.cons_succ]
        exact (Finsupp.embDomain_apply_self (⟨Fin.succ, Fin.succ_injective n⟩ : Fin n ↪ Fin (n + 1)) x j).symm
    rw [h]
    exact coeff_embDomain_rename _ a x
  · rw [if_neg hm, map_zero]
    apply coeff_rename_eq_zero
    rintro ⟨y, hy⟩
    have h2 := DFunLike.congr_fun hy 0
    rw [Finsupp.mapDomain_of_notMem_range, Finsupp.cons_zero] at h2
    · exact hm h2.symm
    · simp

theorem mem_maximalIdeal_iff {k : Type*} [Field k] {n : ℕ} (a : MvPowerSeries (Fin n) (PowerSeries k)) :
    a ∈ maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)) ↔
      PowerSeries.constantCoeff (constantCoeff a) = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, MvPowerSeries.isUnit_iff_constantCoeff,
    PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem exists_eq_unit_mul {k : Type*} [Field k] {n : ℕ}
    (X0 : MvPowerSeries (Fin (n + 1)) (PowerSeries k))
    (h0 : PowerSeries.constantCoeff (constantCoeff X0) = 0)
    (h1 : PowerSeries.constantCoeff (coeff (Finsupp.single 0 1) X0) ≠ 0) :
    ∃ ĉ : MvPowerSeries (Fin n) (PowerSeries k), PowerSeries.constantCoeff (constantCoeff ĉ) = 0 ∧
      ∃ U, IsUnit U ∧ X0 = U * (X 0 - LimitLemma.tailEmb (PowerSeries k) n ĉ) := by
  let Φ : MvPowerSeries (Fin (n + 1)) (PowerSeries k) ≃+*
      PowerSeries (MvPowerSeries (Fin n) (PowerSeries k)) :=
    RingEquivClass.toRingEquiv (MvPowerSeries.finSuccEquiv (PowerSeries k) n)
  have hΦ : ∀ p, Φ p = MvPowerSeries.finSuccEquiv (PowerSeries k) n p := fun _ => rfl
  set g := Φ X0 with hgdef
  have hc0 : PowerSeries.coeff 0 g ∈ maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)) := by
    rw [mem_maximalIdeal_iff, ← coeff_zero_eq_constantCoeff_apply, hgdef, hΦ,
      coeff_coeff_finSuccEquiv, Finsupp.cons_zero_zero, coeff_zero_eq_constantCoeff_apply]
    exact h0
  have hc1 : PowerSeries.coeff 1 g ∉ maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)) := by
    rw [mem_maximalIdeal_iff, ← coeff_zero_eq_constantCoeff_apply, hgdef, hΦ,
      coeff_coeff_finSuccEquiv]
    have h2 : (0 : Fin n →₀ ℕ).cons 1 = Finsupp.single 0 1 := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h2]
    exact h1
  have hord : (g.map (residue (MvPowerSeries (Fin n) (PowerSeries k)))).order = ((1 : ℕ) : ℕ∞) := by
    rw [PowerSeries.order_eq_nat]
    refine ⟨?_, fun i hi => ?_⟩
    · rw [PowerSeries.coeff_map, ne_eq, residue_eq_zero_iff]
      exact hc1
    · have hi0 : i = 0 := by omega
      subst hi0
      rw [PowerSeries.coeff_map, residue_eq_zero_iff]
      exact hc0
  have hg : g.map (residue (MvPowerSeries (Fin n) (PowerSeries k))) ≠ 0 := fun h => by
    rw [h, PowerSeries.order_zero] at hord
    exact ENat.top_ne_natCast 1 hord
  obtain ⟨f, h, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  have hdeg : f.natDegree = 1 := by
    rw [H.natDegree_eq_toNat_order_map, hord]
    rfl
  obtain ⟨a, ha⟩ : ∃ a, f.coeff 0 = a := ⟨_, rfl⟩
  have hf : f = Polynomial.X + Polynomial.C a := by
    rw [← ha]
    exact H.isDistinguishedAt.monic.eq_X_add_C hdeg
  have hf0 : a ∈ maximalIdeal (MvPowerSeries (Fin n) (PowerSeries k)) := by
    rw [← ha]
    exact H.isDistinguishedAt.mem (by omega)
  have e1 : Φ.symm PowerSeries.X = X 0 := by
    rw [RingEquiv.symm_apply_eq, hΦ, MvPowerSeries.finSuccEquiv_X_zero]
  have e2 : Φ.symm (PowerSeries.C a) = LimitLemma.tailEmb (PowerSeries k) n a := by
    rw [RingEquiv.symm_apply_eq, hΦ, finSuccEquiv_tailEmb]
  refine ⟨-a, ?_, Φ.symm h, H.isUnit.map Φ.symm, ?_⟩
  · rw [map_neg, map_neg, (mem_maximalIdeal_iff a).1 hf0, neg_zero]
  · calc X0 = Φ.symm g := (Φ.symm_apply_apply X0).symm
      _ = Φ.symm h * (X 0 - LimitLemma.tailEmb (PowerSeries k) n (-a)) := by
        rw [H.eq_mul, hf, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C, map_mul, map_add,
          e1, e2, map_neg, sub_neg_eq_add, mul_comm]

end WeierstrassOrderOne

end LargeCharacteristic

end
