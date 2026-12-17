import Mathlib

open AlgebraicGeometry CategoryTheory Limits TensorProduct
universe u
namespace Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents

theorem injective_of_isPushout_of_flat {R A B X : CommRingCat.{u}} {f : R ⟶ A} {g : R ⟶ B} {a : A ⟶ X} {b : B ⟶ X}
    (H : IsPushout f g a b) (hf : f.hom.Flat) (hg : Function.Injective g.hom) : Function.Injective a.hom := by
  algebraize [f.hom, g.hom]
  let e := (CommRingCat.isPushout_tensorProduct R A B).isoIsPushout A B H
  have h1 := IsPushout.inl_isoIsPushout_hom A B (CommRingCat.isPushout_tensorProduct R A B) H
  have h2 : Function.Injective (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] B) :=
    Algebra.TensorProduct.includeLeft_injective hg
  rw [← h1]
  exact (e.commRingCatIsoToRingEquiv.injective).comp h2

theorem ker_eq_bot_of_isPullback_of_flat {X' Y : Scheme.{u}} {R R' : CommRingCat.{u}} (φ : R ⟶ R') (hφ : Function.Injective φ.hom)
    (p' : X' ⟶ Spec R) [Flat p'] (β : Y ⟶ X') (iY : Y ⟶ Spec R') (H : IsPullback β iY p' (Spec.map φ)) : β.ker = ⊥ := by
  have hqc : QuasiCompact β := MorphismProperty.of_isPullback (P := @QuasiCompact) H.flip inferInstance
  refine Scheme.IdealSheafData.ext (funext fun U => ?_)
  rw [Scheme.Hom.ker_apply, Scheme.IdealSheafData.ideal_bot]
  have hpush := (isIso_pushoutSection_iff H (US := ⊤) (UT := ⊤) (UX := U.1) le_top le_top (UY := β ⁻¹ᵁ U.1) (by simp)).1
    (isIso_pushoutSection_of_isAffineOpen H _ _ _ (isAffineOpen_top _) (isAffineOpen_top _) U.2)
  have hflat : (p'.appLE ⊤ U.1 le_top).hom.Flat := p'.flat_appLE (isAffineOpen_top _) U.2 _
  have hinjb : Function.Injective ((Spec.map φ).appLE ⊤ ⊤ le_top).hom := by
    have e1 : (Spec.map φ).appLE ⊤ ⊤ le_top = (Scheme.ΓSpecIso R).hom ≫ φ ≫ (Scheme.ΓSpecIso R').inv := by
      rw [← Category.assoc, ← Scheme.ΓSpecIso_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      simp [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rw [e1]
    exact ((Scheme.ΓSpecIso R').symm.commRingCatIsoToRingEquiv.injective.comp hφ).comp
      (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.injective
  have hinj := injective_of_isPushout_of_flat hpush hflat hinjb
  rw [Scheme.Hom.app_eq_appLE]
  exact (RingHom.injective_iff_ker_eq_bot _).1 hinj

end Desingularization.SemistableReduction.SemistableCharts.BaseChangeComponents
