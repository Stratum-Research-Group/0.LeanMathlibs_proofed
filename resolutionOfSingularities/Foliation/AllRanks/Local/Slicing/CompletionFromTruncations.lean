import Foliation.AllRanks.Local.Slicing.ChartCompletionFlat

universe u

namespace Foliation.AllRanks.Local.Slicing

section AdicIso

variable {A C : Type*} [CommRing A] [CommRing C] (g : A →+* C) (J : Ideal A)

theorem pow_le_comap_map_pow (n : ℕ) : J ^ n ≤ (J.map g ^ n).comap g := by
  rw [← Ideal.map_le_iff_le_comap, Ideal.map_pow]

noncomputable def truncationMap (n : ℕ) : A ⧸ J ^ n →+* C ⧸ J.map g ^ n := Ideal.quotientMap _ g (pow_le_comap_map_pow g J n)

theorem truncationMap_mk (n : ℕ) (a : A) : truncationMap g J n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (g a) := Ideal.quotientMap_mk

theorem truncationMap_factorPow {a b : ℕ} (h : a ≤ b) (x : A ⧸ J ^ b) :
    truncationMap g J a (Ideal.Quotient.factorPow J h x) = Ideal.Quotient.factorPow (J.map g) h (truncationMap g J b x) := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.Quotient.factor_mk, truncationMap_mk, truncationMap_mk, Ideal.Quotient.factor_mk]

variable (hbij : ∀ n, Function.Bijective (truncationMap g J n))

noncomputable def truncationMapInv (n : ℕ) : C ⧸ J.map g ^ n →+* A ⧸ J ^ n :=
  (RingEquiv.ofBijective (truncationMap g J n) (hbij n)).symm.toRingHom

theorem truncationMap_truncationMapInv (n : ℕ) (y : C ⧸ J.map g ^ n) : truncationMap g J n (truncationMapInv g J hbij n y) = y :=
  (RingEquiv.ofBijective _ (hbij n)).apply_symm_apply y

theorem truncationMapInv_truncationMap (n : ℕ) (x : A ⧸ J ^ n) : truncationMapInv g J hbij n (truncationMap g J n x) = x :=
  (RingEquiv.ofBijective _ (hbij n)).symm_apply_apply x

theorem truncationMapInv_compatible {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow J h).comp ((truncationMapInv g J hbij b).comp (Ideal.Quotient.mk _)) =
      (truncationMapInv g J hbij a).comp (Ideal.Quotient.mk _) := by
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply]
  apply (hbij a).1
  rw [truncationMap_truncationMapInv, truncationMap_factorPow, truncationMap_truncationMapInv, Ideal.Quotient.factor_mk]

noncomputable def toAdicCompletionOfTruncations : C →+* AdicCompletion J A :=
  AdicCompletion.liftRingHom J (fun n => (truncationMapInv g J hbij n).comp (Ideal.Quotient.mk _)) (truncationMapInv_compatible g J hbij)

theorem evalₐ_toAdicCompletionOfTruncations (n : ℕ) (c : C) :
    AdicCompletion.evalₐ J n (toAdicCompletionOfTruncations g J hbij c) = truncationMapInv g J hbij n (Ideal.Quotient.mk _ c) := by
  unfold toAdicCompletionOfTruncations
  exact AdicCompletion.evalₐ_liftRingHom J _ (truncationMapInv_compatible g J hbij) n c

theorem toAdicCompletionOfTruncations_map (a : A) : toAdicCompletionOfTruncations g J hbij (g a) = algebraMap A _ a := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_toAdicCompletionOfTruncations, ← truncationMap_mk, truncationMapInv_truncationMap, AlgHom.commutes, Ideal.Quotient.algebraMap_eq]

variable [IsAdicComplete (J.map g) C]

omit [IsAdicComplete (J.map g) C] in
theorem truncationMap_evalₐ_compatible {a b : ℕ} (h : a ≤ b) :
    (Ideal.Quotient.factorPow (J.map g) h).comp ((truncationMap g J b).comp (AdicCompletion.evalₐ J b).toRingHom) =
      (truncationMap g J a).comp (AdicCompletion.evalₐ J a).toRingHom := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← truncationMap_factorPow, factorPow_evalₐ]

noncomputable def ofAdicCompletionOfTruncations : AdicCompletion J A →+* C :=
  IsAdicComplete.liftRingHom (J.map g) (fun n => (truncationMap g J n).comp (AdicCompletion.evalₐ J n).toRingHom)
    (truncationMap_evalₐ_compatible g J)

theorem mk_ofAdicCompletionOfTruncations (n : ℕ) (x : AdicCompletion J A) :
    Ideal.Quotient.mk (J.map g ^ n) (ofAdicCompletionOfTruncations g J x) = truncationMap g J n (AdicCompletion.evalₐ J n x) := by
  unfold ofAdicCompletionOfTruncations
  exact IsAdicComplete.mk_liftRingHom _ _ (truncationMap_evalₐ_compatible g J) n x

theorem ofAdicCompletionOfTruncations_toAdicCompletionOfTruncations (c : C) : ofAdicCompletionOfTruncations g J (toAdicCompletionOfTruncations g J hbij c) = c := by
  have key : (fun c => ofAdicCompletionOfTruncations g J (toAdicCompletionOfTruncations g J hbij c)) = id := IsHausdorff.funext' (J.map g) fun n c => by
    rw [mk_ofAdicCompletionOfTruncations, evalₐ_toAdicCompletionOfTruncations, truncationMap_truncationMapInv]
    rfl
  exact congrFun key c

theorem toAdicCompletionOfTruncations_ofAdicCompletionOfTruncations (x : AdicCompletion J A) : toAdicCompletionOfTruncations g J hbij (ofAdicCompletionOfTruncations g J x) = x := by
  apply AdicCompletion.ext_evalₐ
  intro n
  rw [evalₐ_toAdicCompletionOfTruncations, mk_ofAdicCompletionOfTruncations, truncationMapInv_truncationMap]

noncomputable def adicCompletionEquivOfTruncations : C ≃+* AdicCompletion J A :=
  RingEquiv.ofRingHom (toAdicCompletionOfTruncations g J hbij) (ofAdicCompletionOfTruncations g J) (RingHom.ext fun x => toAdicCompletionOfTruncations_ofAdicCompletionOfTruncations g J hbij x)
    (RingHom.ext fun c => ofAdicCompletionOfTruncations_toAdicCompletionOfTruncations g J hbij c)

include hbij in

theorem flat_of_truncations_bijective [IsNoetherianRing A] : g.Flat := by
  letI := g.toAlgebra
  let L : C ≃ₗ[A] AdicCompletion J A :=
    { (adicCompletionEquivOfTruncations g J hbij).toAddEquiv with
      map_smul' := fun a c => by
        simp only [RingHom.id_apply, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
        change toAdicCompletionOfTruncations g J hbij (g a * c) = algebraMap A _ a * toAdicCompletionOfTruncations g J hbij c
        rw [map_mul, toAdicCompletionOfTruncations_map] }
  show Module.Flat A C
  exact Module.Flat.of_linearEquiv L

end AdicIso

end Foliation.AllRanks.Local.Slicing
