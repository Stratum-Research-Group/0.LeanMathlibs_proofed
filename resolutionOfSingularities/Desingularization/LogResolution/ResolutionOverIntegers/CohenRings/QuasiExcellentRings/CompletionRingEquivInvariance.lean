import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularAlgebraInvariance
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints

theorem factorPow_evalAlgHom {R : Type u} [CommRing R] (I : Ideal R) {k n : ℕ} (h : k ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factorPow I h (AdicCompletion.evalₐ I n x) = AdicCompletion.evalₐ I k x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective I R x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  exact AdicCompletion.Ideal.mk_eq_mk I h c

variable {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']

theorem maximalIdeal_pow_le_comap (e : R ≃+* R') (n : ℕ) :
    maximalIdeal R ^ n ≤ (maximalIdeal R' ^ n).comap (e : R →+* R') := by
  intro x hx
  show e x ∈ maximalIdeal R' ^ n
  rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, ← Ideal.map_pow]
  exact Ideal.mem_map_of_mem e hx

noncomputable def completionRingHomLevel (e : R ≃+* R') (n : ℕ) : LocalCompletion R →+* R' ⧸ maximalIdeal R' ^ n :=
  (Ideal.quotientMap _ (e : R →+* R') (maximalIdeal_pow_le_comap e n)).comp
    (AdicCompletion.evalₐ (maximalIdeal R) n).toRingHom

theorem factorPow_comp_completionRingHomLevel (e : R ≃+* R') {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorPow (maximalIdeal R') hle).comp (completionRingHomLevel e n) = completionRingHomLevel e k := by
  ext x
  simp only [completionRingHomLevel, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [← factorPow_evalAlgHom _ hle x]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← hr]
  simp [Ideal.Quotient.factorPow, Ideal.quotientMap_mk]

noncomputable def completionRingHom (e : R ≃+* R') : LocalCompletion R →+* LocalCompletion R' :=
  AdicCompletion.liftRingHom (maximalIdeal R') (completionRingHomLevel e) (fun hle => factorPow_comp_completionRingHomLevel e hle)

theorem evalAlgHom_completionRingHom (e : R ≃+* R') (n : ℕ) (x : LocalCompletion R) :
    AdicCompletion.evalₐ (maximalIdeal R') n (completionRingHom e x) =
      Ideal.quotientMap _ (e : R →+* R') (maximalIdeal_pow_le_comap e n)
        (AdicCompletion.evalₐ (maximalIdeal R) n x) := by
  rw [completionRingHom, AdicCompletion.evalₐ_liftRingHom]
  rfl

theorem completionRingHom_algebraMap (e : R ≃+* R') (r : R) :
    completionRingHom e (algebraMap R (LocalCompletion R) r) = algebraMap R' (LocalCompletion R') (e r) := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalAlgHom_completionRingHom, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
  rfl

theorem completionRingHom_symm_completionRingHom (e : R ≃+* R') (x : LocalCompletion R) :
    completionRingHom e.symm (completionRingHom e x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalAlgHom_completionRingHom, evalAlgHom_completionRingHom]
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ (maximalIdeal R) n x)
  rw [← hr, Ideal.quotientMap_mk, Ideal.quotientMap_mk]
  simp

noncomputable def completionRingEquiv (e : R ≃+* R') : LocalCompletion R ≃+* LocalCompletion R' :=
  { toFun := completionRingHom e
    invFun := completionRingHom e.symm
    left_inv := completionRingHom_symm_completionRingHom e
    right_inv := fun x => by simpa using completionRingHom_symm_completionRingHom e.symm x
    map_mul' := map_mul _
    map_add' := map_add _ }

theorem completionRegularInvariantOfRingEquiv : CompletionRegularInvariantOfRingEquiv.{u} := by
  intro R R' _ _ _ _ e h
  exact isRegularAlgebra_of_ringEquiv e (completionRingEquiv e) (fun r => completionRingHom_algebraMap e r) h

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ExistsBlowupRegularAtCharZeroPoints
