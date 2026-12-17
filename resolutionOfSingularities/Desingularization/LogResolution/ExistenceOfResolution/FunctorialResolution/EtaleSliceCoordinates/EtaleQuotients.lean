import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.EtaleQuotients
open Polynomial TensorProduct

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_quotient_polynomial_of_simple_root {S C : Type u} [CommRing S] [CommRing C] (ψ : S[X] →+* C) (hψ : ψ.Etale)
    (h : S[X]) (hm : h.Monic) (hu : IsUnit (ψ (derivative h))) :
    ((Ideal.Quotient.mk (Ideal.span {ψ h})).comp (ψ.comp Polynomial.C)).Etale := by
  letI : Algebra S[X] C := ψ.toAlgebra
  haveI : Algebra.Etale S[X] C := hψ
  let L := Localization.Away (derivative h)
  letI : Algebra L C := (IsLocalization.Away.lift (derivative h) (S := L) hu).toAlgebra
  haveI : IsScalarTower S[X] L C := IsScalarTower.of_algebraMap_eq fun x =>
    (IsLocalization.lift_eq (M := Submonoid.powers (derivative h)) (S := L) _ x).symm
  haveI : Algebra.Etale S[X] L := Algebra.Etale.of_isLocalizationAway (derivative h)
  haveI : Algebra.Etale L C := Algebra.Etale.of_restrictScalars S[X] L C
  let P : StandardEtalePair S := ⟨h, hm, derivative h, ⟨1, 0, 1, by simp⟩⟩
  let I : Ideal L := Ideal.span {algebraMap S[X] L h}
  let Q := L ⧸ I
  haveI : Algebra.Etale S Q := Algebra.Etale.of_equiv P.equivAwayQuotient
  have e1 : (algebraMap S Q).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have e2 : (algebraMap Q (Q ⊗[L] C)).Etale := RingHom.etale_algebraMap.mpr inferInstance
  have e12 := RingHom.Etale.stableUnderComposition _ _ e1 e2
  have hI : I.map (algebraMap L C) = Ideal.span {ψ h} := by
    rw [Ideal.map_span, Set.image_singleton, ← IsScalarTower.algebraMap_apply]
    rfl
  let E : (Q ⊗[L] C) ≃+* C ⧸ Ideal.span {ψ h} :=
    (Algebra.TensorProduct.comm L Q C).toRingEquiv.trans
      ((Algebra.TensorProduct.quotIdealMapEquivTensorQuot C I).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq hI))
  have E3 := RingHom.Etale.respectsIso.left _ E e12
  convert E3 using 1
  ext s
  simp only [E, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.trans_apply, AlgEquiv.coe_ringEquiv]
  rw [show algebraMap Q (Q ⊗[L] C) (algebraMap S Q s) = algebraMap S Q s ⊗ₜ[L] (1 : C) from rfl,
    Algebra.TensorProduct.comm_tmul,
    show algebraMap S Q s = Ideal.Quotient.mk I (algebraMap S L s) from rfl,
    Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul]
  change _ = Ideal.quotEquivOfEq hI (Ideal.Quotient.mk _ (algebraMap S L s • (1 : C)))
  rw [Ideal.quotEquivOfEq_mk, Algebra.smul_def, mul_one,
    IsScalarTower.algebraMap_apply S S[X] L, ← IsScalarTower.algebraMap_apply S[X] L C]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_quotient_mvPolynomial_of_simple_root {σ R C : Type u} [CommRing R] [CommRing C] (φ : MvPolynomial (Option σ) R →+* C)
    (hφ : φ.Etale) (g : ℤ[X]) (hg : g.Monic)
    (hu : IsUnit ((derivative g).eval₂ (Int.castRingHom C) (φ (MvPolynomial.X none)))) :
    ((Ideal.Quotient.mk (Ideal.span {g.eval₂ (Int.castRingHom C) (φ (MvPolynomial.X none))})).comp
      (φ.comp (MvPolynomial.rename (R := R) (some : σ → Option σ)).toRingHom)).Etale := by
  let e := (MvPolynomial.optionEquivLeft R σ).symm.toRingEquiv
  let ψ : (MvPolynomial σ R)[X] →+* C := φ.comp e.toRingHom
  have hψ : ψ.Etale := RingHom.Etale.respectsIso.right _ e hφ
  have hψX : ψ Polynomial.X = φ (MvPolynomial.X none) := by
    simp only [ψ, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      AlgEquiv.coe_ringEquiv]
    congr 1
    rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_X_none]
  have hψC : ψ.comp Polynomial.C =
      φ.comp (MvPolynomial.rename (R := R) (some : σ → Option σ)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp only [ψ, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_C]
      congr 1
      rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_C]
    · intro i
      simp only [ψ, e, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        AlgEquiv.coe_ringEquiv, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
      congr 1
      rw [AlgEquiv.symm_apply_eq, MvPolynomial.optionEquivLeft_X_some]
  have hψh : ∀ p : ℤ[X], ψ (p.map (Int.castRingHom (MvPolynomial σ R))) =
      p.eval₂ (Int.castRingHom C) (φ (MvPolynomial.X none)) := by
    intro p
    rw [Polynomial.map, Polynomial.hom_eval₂, hψX]
    congr 1
    exact RingHom.ext_int _ _
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_quotient_polynomial_of_simple_root ψ hψ (g.map (Int.castRingHom (MvPolynomial σ R))) (hg.map _)
    (by rw [derivative_map, hψh]; exact hu)
  rwa [hψh, hψC] at this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.EtaleQuotients
