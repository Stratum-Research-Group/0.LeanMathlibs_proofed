import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartRingKernel

open MvPolynomial

theorem ker_chartRingHom_eq {O : Type*} [CommRing O] {ι : Type*} {κ : Type*} [Fintype κ]
    {Ω : Type*} [Field Ω] [Algebra O Ω] {T : Type*} [CommRing T] [IsDomain T] [Algebra O T]
    (b : κ → ι) (π : O) (t : ι → Ω) (x0 : Ω)
    (ht : Function.Injective (aeval t : MvPolynomial ι O →ₐ[O] Ω))
    (hrel : x0 * ∏ j, t (b j) = algebraMap O Ω π)
    (P : Option ι → T) (hP : P none * ∏ j, P (some (b j)) = algebraMap O T π)
    (hP0 : ∏ j, P (some (b j)) ≠ 0)
    (c : MvPolynomial (Option ι) O) (hc : aeval (fun o => Option.elim o x0 t) c = 0) :
    aeval P c = 0 := by
  classical
  set d : MvPolynomial ι O := ∏ j, X (b j) with hd
  have hgd : (aeval t : MvPolynomial ι O →ₐ[O] Ω).toRingHom d = ∏ j, t (b j) := by simp [hd]
  by_cases hprod : ∏ j, t (b j) = 0
  · exfalso
    have h0 : (aeval t : MvPolynomial ι O →ₐ[O] Ω) d = 0 := by rw [← hgd] at hprod; exact hprod
    have hd0 : d = 0 := ht (by rw [h0, map_zero])
    have : (∏ j, P (some (b j))) = aeval (fun j => P (some j)) d := by simp [hd]
    exact hP0 (by rw [this, hd0, map_zero])
  have hu1 : IsUnit ((aeval t : MvPolynomial ι O →ₐ[O] Ω).toRingHom d) := by
    rw [hgd]; exact isUnit_iff_ne_zero.2 hprod
  let L := Localization.Away d
  let φ1 : L →+* Ω := IsLocalization.Away.lift d hu1
  let F := FractionRing T
  let g2 : MvPolynomial ι O →+* F :=
    (algebraMap T F).comp (aeval (fun j => P (some j)) : MvPolynomial ι O →ₐ[O] T).toRingHom
  have hg2d : g2 d = algebraMap T F (∏ j, P (some (b j))) := by simp [g2, hd]
  have hu2 : IsUnit (g2 d) := by
    rw [hg2d]; exact isUnit_iff_ne_zero.2 ((map_ne_zero_iff _ (IsFractionRing.injective T F)).2 hP0)
  let φ2 : L →+* F := IsLocalization.Away.lift d hu2
  let e : Option ι → L := fun o => Option.elim o
    (algebraMap (MvPolynomial ι O) L (C π) * IsLocalization.Away.invSelf (S := L) d)
    (fun j => algebraMap (MvPolynomial ι O) L (X j))
  let ε : MvPolynomial (Option ι) O →+* L := eval₂Hom ((algebraMap (MvPolynomial ι O) L).comp C) e
  have hinv := IsLocalization.Away.mul_invSelf (S := L) d
  have k1 : (∏ j, t (b j)) * φ1 (IsLocalization.Away.invSelf (S := L) d) = 1 := by
    have := congrArg φ1 hinv
    rw [map_mul, IsLocalization.Away.lift_eq, map_one, hgd] at this
    exact this
  have k2 : algebraMap T F (∏ j, P (some (b j))) * φ2 (IsLocalization.Away.invSelf (S := L) d) = 1 := by
    have := congrArg φ2 hinv
    rw [map_mul, IsLocalization.Away.lift_eq, map_one, hg2d] at this
    exact this
  have e1 : φ1.comp ε = (aeval (fun o => Option.elim o x0 t) : MvPolynomial (Option ι) O →ₐ[O] Ω).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ε, φ1, IsLocalization.Away.lift_eq]
    · intro o
      cases o with
      | none =>
        simp only [RingHom.comp_apply, ε, e, eval₂Hom_X', Option.elim_none, map_mul, φ1,
          IsLocalization.Away.lift_eq]
        simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X, Option.elim_none]
        have k1' := k1
        simp only [φ1] at k1'
        rw [← hrel, mul_assoc]; exact (congrArg (x0 * ·) k1').trans (mul_one x0)
      | some j =>
        simp [ε, e, φ1, IsLocalization.Away.lift_eq]
  have e2 : φ2.comp ε = (algebraMap T F).comp (aeval P : MvPolynomial (Option ι) O →ₐ[O] T).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ε, φ2, g2, IsLocalization.Away.lift_eq]
    · intro o
      cases o with
      | none =>
        simp only [RingHom.comp_apply, ε, e, eval₂Hom_X', Option.elim_none, map_mul, φ2,
          IsLocalization.Away.lift_eq]
        simp only [g2, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_C, aeval_X]
        have k2' := k2
        simp only [φ2] at k2'
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply O T F, ← hP, map_mul, mul_assoc]
        exact (congrArg (algebraMap T F (P none) * ·) k2').trans (mul_one _)
      | some j =>
        simp [ε, e, φ2, g2, IsLocalization.Away.lift_eq]
  have hinj1 : Function.Injective φ1 := by
    exact (IsLocalization.lift_injective_iff (M := Submonoid.powers d) (S := L) _).2
      (fun x y => ⟨fun h => by
        rw [← IsLocalization.Away.lift_eq (S := L) d hu1 x, ← IsLocalization.Away.lift_eq (S := L) d hu1 y, h],
        fun h => by rw [ht h]⟩)
  have hε : ε c = 0 := hinj1 (by
    have := congrArg (fun f => f c) e1
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at this
    rw [this, hc, map_zero])
  have := congrArg (fun f => f c) e2
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hε, map_zero] at this
  exact (map_eq_zero_iff _ (IsFractionRing.injective T F)).1 this.symm

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ChartRingKernel
