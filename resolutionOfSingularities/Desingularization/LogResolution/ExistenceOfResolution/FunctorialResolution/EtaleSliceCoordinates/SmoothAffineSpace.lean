import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.AffineGluing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SmoothAffineSpace
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.homOfVector_comp_eq_map {X V : Scheme.{u}} (W : V.Opens) {n : Type u} (f' : X ⟶ W.toScheme)
    (v : n → Γ(X, ⊤)) :
    AffineSpace.homOfVector (f' ≫ W.ι) v = AffineSpace.homOfVector f' v ≫ AffineSpace.map n W.ι := by
  ext1
  · simp [AffineSpace.map_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.ringHom_etale_of_etale_homOfVector {V Y : Scheme.{u}} (a : Y ⟶ V) {n : Type u} (β : n → Γ(Y, ⊤))
    (hE : Etale (AffineSpace.homOfVector a β)) (V1 : V.Opens) (hV1 : IsAffineOpen V1)
    (D : Y.Opens) (hD : IsAffineOpen D) (e : D ≤ a ⁻¹ᵁ V1) :
    RingHom.Etale (MvPolynomial.eval₂Hom (a.appLE V1 D e).hom
      (fun i => (Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom (β i))) := by
  have : IsAffine D.toScheme := hD
  have : IsAffine V1.toScheme := hV1
  have hc : D.ι ≫ AffineSpace.homOfVector a β =
      AffineSpace.homOfVector (a.resLE V1 D e) (D.ι.appTop ∘ β) ≫ AffineSpace.map n V1.ι := by
    rw [AffineSpace.comp_homOfVector, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.homOfVector_comp_eq_map, Scheme.Hom.resLE_comp_ι]
  have h1 : Etale (AffineSpace.homOfVector (a.resLE V1 D e) (D.ι.appTop ∘ β) ≫
      AffineSpace.map n V1.ι) := by
    rw [← hc]; infer_instance
  have : IsOpenImmersion (AffineSpace.map n V1.ι) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (AffineSpace.isPullback_map (n := n) V1.ι).flip inferInstance
  have h2 : Etale (AffineSpace.homOfVector (a.resLE V1 D e) (D.ι.appTop ∘ β)) :=
    Etale.of_comp _ (AffineSpace.map n V1.ι)
  have h3 : Etale (AffineSpace.homOfVector (a.resLE V1 D e) (D.ι.appTop ∘ β) ≫
      (AffineSpace.isoOfIsAffine n V1.toScheme).hom) := inferInstance
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.homOfVector_comp_isoOfIsAffine] at h3
  have h4 : ∀ {R : CommRingCat.{u}} (q : Spec Γ(D.toScheme, ⊤) ⟶ Spec R),
      Etale (D.toScheme.toSpecΓ ≫ q) → Etale q := by
    intro R q hq
    have : q = inv D.toScheme.toSpecΓ ≫ (D.toScheme.toSpecΓ ≫ q) := by simp
    rw [this]; infer_instance
  have h5 := HasRingHomProperty.Spec_iff (P := @Etale).mp (h4 _ h3)
  let eV : Γ(V, V1) ≃+* Γ(V1.toScheme, ⊤) := V1.topIso.symm.commRingCatIsoToRingEquiv
  let e1 : MvPolynomial n Γ(V, V1) ≃+* MvPolynomial n Γ(V1.toScheme, ⊤) :=
    MvPolynomial.mapEquiv n eV
  let eD : Γ(D.toScheme, ⊤) ≃+* Γ(Y, D) := D.topIso.commRingCatIsoToRingEquiv
  have E := RingHom.Etale.respectsIso.right _ e1 (RingHom.Etale.respectsIso.left _ eD h5)
  convert E using 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [e1, eV, eD, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply,
      RingHom.coe_coe, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C, MvPolynomial.eval₂Hom_C,
      CommRingCat.hom_ofHom, Scheme.Hom.appTop, Scheme.Hom.resLE_app_top]
    simp only [CommRingCat.comp_apply]
    change _ = D.topIso.hom (D.topIso.inv ((a.appLE V1 D e) (V1.topIso.hom (V1.topIso.inv r))))
    rw [Iso.inv_hom_id_apply, Iso.inv_hom_id_apply]
  · intro i
    simp only [e1, eV, eD, RingEquiv.toRingHom_eq_coe, RingHom.coe_comp, Function.comp_apply,
      RingHom.coe_coe, MvPolynomial.mapEquiv_apply, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X',
      CommRingCat.hom_ofHom]
    change _ = D.topIso.hom (D.ι.appTop (β i))
    rw [← CommRingCat.comp_apply, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_hom]
    erw [← Y.presheaf.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.smooth_affineSpace_over (n : Type u) [Finite n] (S : Scheme.{u}) : Smooth (𝔸(n; S) ↘ S) :=
  MorphismProperty.pullback_fst _ _ <| by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom MvPolynomial.C)),
    MorphismProperty.cancel_right_of_respectsIso (P := @Smooth),
    HasRingHomProperty.Spec_iff (P := @Smooth)]
  change RingHom.Smooth (algebraMap (ULift ℤ) (MvPolynomial n (ULift ℤ)))
  rw [RingHom.smooth_algebraMap]
  exact { formallySmooth := inferInstance, finitePresentation := inferInstance }

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SmoothAffineSpace
