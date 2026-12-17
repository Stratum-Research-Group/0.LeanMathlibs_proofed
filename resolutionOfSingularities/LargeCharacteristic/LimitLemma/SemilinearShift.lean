import LargeCharacteristic.LimitLemma.SemilinearRing
import LargeCharacteristic.LimitLemma.SemilinearTheta

noncomputable section

namespace LargeCharacteristic

namespace LimitLemma

open MvPowerSeries

universe u

namespace Setting

variable {p n : ℕ} (S : Setting.{u} p n)

theorem semilinearShift_exists (c : Fin n → S.Oint) (hc : ∀ i, ∃ N : ℕ, c i ^ N ∈ S.lamIdeal) :
    ∃ Φ : MvPowerSeries (Fin n) S.Oint →+* MvPowerSeries (Fin n) S.Oint,
      (∀ z, Φ (C z) = C z) ∧ ∀ i, Φ (X i) = C (c i) + X i := by
  obtain ⟨Φ, hC, hX⟩ := AdicSubst.exists_ringHom (A := S.Oint) S.lamIdeal
    (fun i => C (c i) + X i) fun i => by simpa using hc i
  exact ⟨Φ, fun z => by rw [hC]; rfl, hX⟩

def semilinearShift : MvPowerSeries (Fin n) S.Oint →+* MvPowerSeries (Fin n) S.Oint :=
  (S.semilinearShift_exists S.xiO S.xiO_pow_mem).choose

def semilinearUnshift : MvPowerSeries (Fin n) S.Oint →+* MvPowerSeries (Fin n) S.Oint :=
  (S.semilinearShift_exists (fun i => -S.xiO i) fun i => S.negXiO_pow_mem i).choose

theorem semilinearShift_C (z : S.Oint) : S.semilinearShift (C z) = C z :=
  (S.semilinearShift_exists S.xiO S.xiO_pow_mem).choose_spec.1 z

theorem semilinearShift_X (i : Fin n) : S.semilinearShift (X i) = C (S.xiO i) + X i :=
  (S.semilinearShift_exists S.xiO S.xiO_pow_mem).choose_spec.2 i

theorem semilinearUnshift_C (z : S.Oint) : S.semilinearUnshift (C z) = C z :=
  (S.semilinearShift_exists (fun i => -S.xiO i) fun i => S.negXiO_pow_mem i).choose_spec.1 z

theorem semilinearUnshift_X (i : Fin n) : S.semilinearUnshift (X i) = C (-S.xiO i) + X i :=
  (S.semilinearShift_exists (fun i => -S.xiO i) fun i => S.negXiO_pow_mem i).choose_spec.2 i

theorem semilinearUnshift_comp_shift :
    S.semilinearUnshift.comp S.semilinearShift = RingHom.id _ := by
  have hX : ∀ i, S.semilinearUnshift.comp S.semilinearShift (X i) = X i := by
    intro i
    rw [RingHom.comp_apply, semilinearShift_X, map_add, semilinearUnshift_C, semilinearUnshift_X,
      map_neg]
    ring
  refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun z => ?_) (fun i => ?_)
    (fun i => ⟨1, ?_⟩)
  · rw [RingHom.comp_apply, semilinearShift_C, semilinearUnshift_C]
    rfl
  · rw [hX]
    rfl
  · rw [hX]
    simp

theorem semilinearShift_comp_unshift :
    S.semilinearShift.comp S.semilinearUnshift = RingHom.id _ := by
  have hX : ∀ i, S.semilinearShift.comp S.semilinearUnshift (X i) = X i := by
    intro i
    rw [RingHom.comp_apply, semilinearUnshift_X, map_add, semilinearShift_C, semilinearShift_X,
      map_neg]
    ring
  refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun z => ?_) (fun i => ?_)
    (fun i => ⟨1, ?_⟩)
  · rw [RingHom.comp_apply, semilinearUnshift_C, semilinearShift_C]
    rfl
  · rw [hX]
    rfl
  · rw [hX]
    simp

theorem semilinearShift_injective : Function.Injective S.semilinearShift := by
  intro f g h
  have := congrArg S.semilinearUnshift h
  rwa [← RingHom.comp_apply, ← RingHom.comp_apply, semilinearUnshift_comp_shift] at this

theorem semilinearShift_comp_map :
    S.semilinearShift.comp (MvPowerSeries.map (algebraMap (PowerSeries S.k) S.Oint)) =
      S.expansionO := by
  refine AdicSubst.ringHom_eq_of_isHausdorff S.lamIdeal _ _ (fun r => ?_) (fun i => ?_)
    (fun i => ?_)
  · rw [RingHom.comp_apply, map_C, semilinearShift_C, expansionO_C]
  · rw [RingHom.comp_apply, map_X, semilinearShift_X, expansionO_X]
  · rw [RingHom.comp_apply, map_X, semilinearShift_X]
    simpa using S.xiO_pow_mem i

theorem semilinear_io_eq (g : S.Lam) :
    S.io g = MvPowerSeries.map S.valO (S.expansionO g) := by
  rw [S.io_eq_expansion]
  rfl

theorem semilinearSum_eq_map (Q : ℕ) (u : Fin S.semilinearRank → S.Lam) :
    S.semilinearSum Q u = MvPowerSeries.map S.valO (S.semilinearShift
      (∑ i, C (S.semilinearBasis i ^ Q) *
        MvPowerSeries.map (algebraMap (PowerSeries S.k) S.Oint) (u i))) := by
  simp only [semilinearSum, map_sum, map_mul, semilinearShift_C, map_C]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← RingHom.comp_apply S.semilinearShift, semilinearShift_comp_map, ← semilinear_io_eq]
  rfl

theorem semilinearSum_eq_zero [Fact p.Prime] (e : ℕ) {u : Fin S.semilinearRank → S.Lam}
    (h : S.semilinearSum (p ^ e) u = 0) : u = 0 := by
  rw [semilinearSum_eq_map, ← map_zero (MvPowerSeries.map S.valO)] at h
  have h1 := S.map_valO_injective h
  rw [← map_zero S.semilinearShift] at h1
  have h2 := S.semilinearShift_injective h1
  funext i
  refine MvPowerSeries.ext fun c => ?_
  have hc := congrArg (coeff c) h2
  simp only [map_sum, coeff_C_mul, coeff_map, map_zero] at hc
  have hK := congrArg (fun x : S.Oint => (x : S.K')) hc
  simp only [AddSubmonoidClass.coe_finsetSum, ZeroMemClass.coe_zero] at hK
  have hli := Fintype.linearIndependent_iff.1 (S.semilinearTheta_pow_linearIndependent e)
    (fun i => algebraMap (PowerSeries S.k) (LaurentSeries S.k) (coeff c (u i))) (by
      rw [← hK]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, ← IsScalarTower.algebraMap_apply, mul_comm]
      rfl) i
  have := IsFractionRing.injective (PowerSeries S.k) (LaurentSeries S.k)
    (hli.trans (map_zero _).symm)
  simpa using this

theorem semilinearSum_of_map (G : MvPowerSeries (Fin n) S.Oint) :
    ∃ u : Fin S.semilinearRank → S.Lam, MvPowerSeries.map S.valO G = S.semilinearSum 1 u := by
  classical
  let H := S.semilinearUnshift G
  let u : Fin S.semilinearRank → S.Lam := fun i c => S.semilinearBasis.repr (coeff c H) i
  refine ⟨u, ?_⟩
  have hH : H = ∑ i, C (S.semilinearBasis i ^ 1) *
      MvPowerSeries.map (algebraMap (PowerSeries S.k) S.Oint) (u i) := by
    refine MvPowerSeries.ext fun c => ?_
    simp only [map_sum, coeff_C_mul, coeff_map, pow_one]
    conv_lhs => rw [← S.semilinearBasis.sum_repr (coeff c H)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  rw [semilinearSum_eq_map, ← hH]
  congr 1
  show G = (S.semilinearShift.comp S.semilinearUnshift) G
  rw [semilinearShift_comp_unshift]
  rfl

end Setting

end LimitLemma

end LargeCharacteristic

end
