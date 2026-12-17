import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.AffineGluing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.BasicOpenCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.basicOpenCoordinates {Y : Scheme.{u}} {U0 : Y.Opens} (s : Γ(Y, U0)) {n : ℕ} (β : Fin n → Γ(Y, U0)) :
    ULift.{u} (Fin n) → Γ((Y.basicOpen s).toScheme, ⊤) :=
  fun i => (Y.basicOpen s).topIso.inv (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op (β i.down))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_basicOpen_homOfVector_of_ringHom_etale {V Y : Scheme.{u}} (f : Y ⟶ V) (V1 : V.Opens) (hV1 : IsAffineOpen V1)
    (U0 : Y.Opens) (hU0 : IsAffineOpen U0) (h0 : U0 ≤ f ⁻¹ᵁ V1) (s : Γ(Y, U0)) {n : ℕ}
    (β : Fin n → Γ(Y, U0))
    (E : RingHom.Etale ((algebraMap Γ(Y, U0) (Localization.Away s)).comp
      (MvPolynomial.eval₂Hom (f.appLE V1 U0 h0).hom β))) :
    Etale (AffineSpace.homOfVector ((Y.basicOpen s).ι ≫ f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.basicOpenCoordinates s β)) := by
  have hle : Y.basicOpen s ≤ f ⁻¹ᵁ V1 := (Y.basicOpen_le s).trans h0
  have : IsAffine (Y.basicOpen s).toScheme := hU0.basicOpen s
  have : IsAffine V1.toScheme := hV1
  rw [← Scheme.Hom.resLE_comp_ι f hle]
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_homOfVector_comp_ι
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_homOfVector_of_ringHom_etale
  have := hU0.isLocalization_basicOpen s
  let e := IsLocalization.algEquiv (Submonoid.powers s) (Localization.Away s) Γ(Y, Y.basicOpen s)
  have E2 : RingHom.Etale ((algebraMap Γ(Y, U0) Γ(Y, Y.basicOpen s)).comp
      (MvPolynomial.eval₂Hom (f.appLE V1 U0 h0).hom β)) := by
    have := RingHom.Etale.respectsIso.left _ e.toRingEquiv E
    have h1 : (e.toRingEquiv.toRingHom).comp (algebraMap Γ(Y, U0) (Localization.Away s)) =
        algebraMap Γ(Y, U0) Γ(Y, Y.basicOpen s) := RingHom.ext fun x => e.commutes x
    rwa [← RingHom.comp_assoc, h1] at this
  let e1 : MvPolynomial (ULift.{u} (Fin n)) Γ(V1.toScheme, ⊤) ≃+* MvPolynomial (Fin n) Γ(V, V1) :=
    (MvPolynomial.mapEquiv (ULift.{u} (Fin n)) V1.topIso.commRingCatIsoToRingEquiv).trans
      (MvPolynomial.renameEquiv Γ(V, V1) Equiv.ulift).toRingEquiv
  let e2 : Γ(Y, Y.basicOpen s) ≃+* Γ((Y.basicOpen s).toScheme, ⊤) :=
    (Y.basicOpen s).topIso.symm.commRingCatIsoToRingEquiv
  have E3 := RingHom.Etale.respectsIso.right _ e1 (RingHom.Etale.respectsIso.left _ e2 E2)
  convert E3 using 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [e1, e2]
    change _ = (Y.presheaf.map _).hom ((Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom
      ((f.appLE V1 U0 h0).hom _))
    rw [← CommRingCat.comp_apply (f.appLE V1 U0 h0), Scheme.Hom.appLE_map]
    rfl
  · intro i
    simp [e1, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.basicOpenCoordinates]
    rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.BasicOpenCoordinates
