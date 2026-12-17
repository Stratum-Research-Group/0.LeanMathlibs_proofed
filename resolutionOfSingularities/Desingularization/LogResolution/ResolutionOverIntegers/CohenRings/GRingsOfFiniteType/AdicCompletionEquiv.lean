import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GRingsOfFiniteType.GRingsOfFiniteType
open IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.AdicCompletionIdentification

theorem factorPow_evalAlgHom {S : Type u} [CommRing S] (K : Ideal S) {k n : ℕ} (h : k ≤ n)
    (x : AdicCompletion K S) :
    Ideal.Quotient.factorPow K h (AdicCompletion.evalₐ K n x) = AdicCompletion.evalₐ K k x := by
  obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective K S x
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk]
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  exact AdicCompletion.Ideal.mk_eq_mk K h c

variable {R C : Type u} [CommRing R] [CommRing C] (I : Ideal R) (J : Ideal C) (f : R →+* C)
  (hf : ∀ n, I ^ n ≤ (J ^ n).comap f)

theorem factorPow_quotientMap {k n : ℕ} (hle : k ≤ n) (a : R ⧸ I ^ n) :
    Ideal.Quotient.factorPow J hle (Ideal.quotientMap (J ^ n) f (hf n) a) =
      Ideal.quotientMap (J ^ k) f (hf k) (Ideal.Quotient.factorPow I hle a) := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk, Ideal.quotientMap_mk]

noncomputable def levelMap (n : ℕ) : AdicCompletion I R →+* C ⧸ J ^ n :=
  (Ideal.quotientMap (J ^ n) f (hf n)).comp (AdicCompletion.evalₐ I n).toRingHom

theorem factorPow_comp_levelMap {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorPow J hle).comp (levelMap I J f hf n) = levelMap I J f hf k := by
  ext x
  simp only [levelMap, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [factorPow_quotientMap I J f hf hle, factorPow_evalAlgHom I hle]

noncomputable def completionMap : AdicCompletion I R →+* AdicCompletion J C :=
  AdicCompletion.liftRingHom J (levelMap I J f hf) (fun hle => factorPow_comp_levelMap I J f hf hle)

theorem evalAlgHom_completionMap (n : ℕ) (x : AdicCompletion I R) :
    AdicCompletion.evalₐ J n (completionMap I J f hf x) =
      Ideal.quotientMap (J ^ n) f (hf n) (AdicCompletion.evalₐ I n x) := by
  rw [completionMap, AdicCompletion.evalₐ_liftRingHom]
  rfl

variable (hb : ∀ n, Function.Bijective (Ideal.quotientMap (J ^ n) f (hf n)))

noncomputable def quotientPowEquiv (n : ℕ) : R ⧸ I ^ n ≃+* C ⧸ J ^ n := RingEquiv.ofBijective _ (hb n)

theorem quotientMap_quotientPowEquiv_symm (n : ℕ) (y : C ⧸ J ^ n) :
    Ideal.quotientMap (J ^ n) f (hf n) ((quotientPowEquiv I J f hf hb n).symm y) = y :=
  (quotientPowEquiv I J f hf hb n).apply_symm_apply y

theorem quotientPowEquiv_symm_quotientMap (n : ℕ) (a : R ⧸ I ^ n) :
    (quotientPowEquiv I J f hf hb n).symm (Ideal.quotientMap (J ^ n) f (hf n) a) = a :=
  (quotientPowEquiv I J f hf hb n).symm_apply_apply a

noncomputable def levelMapInv (n : ℕ) : AdicCompletion J C →+* R ⧸ I ^ n :=
  (quotientPowEquiv I J f hf hb n).symm.toRingHom.comp (AdicCompletion.evalₐ J n).toRingHom

theorem factorPow_comp_levelMapInv {k n : ℕ} (hle : k ≤ n) :
    (Ideal.Quotient.factorPow I hle).comp (levelMapInv I J f hf hb n) = levelMapInv I J f hf hb k := by
  ext x
  apply (hb k).1
  simp only [levelMapInv, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [← factorPow_quotientMap I J f hf hle, quotientMap_quotientPowEquiv_symm, quotientMap_quotientPowEquiv_symm, factorPow_evalAlgHom J hle]

noncomputable def completionMapInv : AdicCompletion J C →+* AdicCompletion I R :=
  AdicCompletion.liftRingHom I (levelMapInv I J f hf hb) (fun hle => factorPow_comp_levelMapInv I J f hf hb hle)

theorem evalAlgHom_completionMapInv (n : ℕ) (x : AdicCompletion J C) :
    AdicCompletion.evalₐ I n (completionMapInv I J f hf hb x) = (quotientPowEquiv I J f hf hb n).symm (AdicCompletion.evalₐ J n x) := by
  rw [completionMapInv, AdicCompletion.evalₐ_liftRingHom]
  rfl

theorem completionMap_completionMapInv (x : AdicCompletion J C) : completionMap I J f hf (completionMapInv I J f hf hb x) = x :=
  AdicCompletion.ext_evalₐ fun n => by rw [evalAlgHom_completionMap, evalAlgHom_completionMapInv, quotientMap_quotientPowEquiv_symm]

theorem completionMapInv_completionMap (x : AdicCompletion I R) : completionMapInv I J f hf hb (completionMap I J f hf x) = x :=
  AdicCompletion.ext_evalₐ fun n => by rw [evalAlgHom_completionMapInv, evalAlgHom_completionMap, quotientPowEquiv_symm_quotientMap]

include hb in
theorem exists_ringEquiv_adicCompletion : ∃ e : AdicCompletion I R ≃+* AdicCompletion J C,
    ∀ r : R, e (algebraMap R _ r) = algebraMap C _ (f r) := by
  let e : AdicCompletion I R ≃+* AdicCompletion J C :=
    { toFun := completionMap I J f hf
      invFun := completionMapInv I J f hf hb
      left_inv := completionMapInv_completionMap I J f hf hb
      right_inv := completionMap_completionMapInv I J f hf hb
      map_mul' := map_mul _
      map_add' := map_add _ }
  refine ⟨e, fun r => ?_⟩
  show completionMap I J f hf (algebraMap R _ r) = _
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalAlgHom_completionMap, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of, Ideal.quotientMap_mk]
  rfl

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.GRingBaseChange.AdicCompletionIdentification
