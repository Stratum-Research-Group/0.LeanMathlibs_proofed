import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.AffineGluing
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.homOfVector_comp_isoOfIsAffine {X S : Scheme.{u}} [IsAffine S] {n : Type u} (f : X ⟶ S)
    (v : n → Γ(X, ⊤)) :
    AffineSpace.homOfVector f v ≫ (AffineSpace.isoOfIsAffine n S).hom =
      X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom f.appTop.hom v)) := by
  rw [AffineSpace.isoOfIsAffine_hom, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc,
    ← Spec.map_comp]
  congr 2
  ext1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, AffineSpace.homOfVector_over]
  · intro i
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, MvPolynomial.eval₂Hom_X']
    exact AffineSpace.homOfVector_appTop_coord f v i

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_homOfVector_of_ringHom_etale {X S : Scheme.{u}} [IsAffine X] [IsAffine S] {n : Type u}
    (f : X ⟶ S) (v : n → Γ(X, ⊤)) (h : RingHom.Etale (MvPolynomial.eval₂Hom f.appTop.hom v)) :
    Etale (AffineSpace.homOfVector f v) := by
  have h1 : Etale (Spec.map (CommRingCat.ofHom (MvPolynomial.eval₂Hom f.appTop.hom v))) :=
    HasRingHomProperty.Spec_iff.mpr h
  have h2 : Etale (AffineSpace.homOfVector f v ≫ (AffineSpace.isoOfIsAffine n S).hom) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.homOfVector_comp_isoOfIsAffine]
    infer_instance
  have e : AffineSpace.homOfVector f v =
      (AffineSpace.homOfVector f v ≫ (AffineSpace.isoOfIsAffine n S).hom) ≫
        (AffineSpace.isoOfIsAffine n S).inv := by simp
  rw [e]
  infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_homOfVector_comp_ι {X V : Scheme.{u}} (W : V.Opens) {n : Type u} (f' : X ⟶ W.toScheme)
    (v : n → Γ(X, ⊤)) (h : Etale (AffineSpace.homOfVector f' v)) :
    Etale (AffineSpace.homOfVector (f' ≫ W.ι) v) := by
  have e : AffineSpace.homOfVector (f' ≫ W.ι) v =
      AffineSpace.homOfVector f' v ≫ AffineSpace.map n W.ι := by
    ext1
    · simp [AffineSpace.map_over]
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]
  have : IsOpenImmersion (AffineSpace.map n W.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map (n := n) W.ι).flip inferInstance
  rw [e]
  infer_instance

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.AffineGluing
