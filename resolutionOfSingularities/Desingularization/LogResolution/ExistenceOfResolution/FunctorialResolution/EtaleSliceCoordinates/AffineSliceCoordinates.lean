import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.BasicOpenCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.EtaleQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.KernelsOfRestriction
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SmoothAffineSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.AffineSliceCoordinates
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.isUnit_restrict_of_le_basicOpen {Y : Scheme.{u}} (s : Γ(Y, ⊤)) (D : Y.Opens) (h : D ≤ Y.basicOpen s) :
    IsUnit ((Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom s) := by
  have hb := Y.toRingedSpace.isUnit_res_basicOpen s
  have hm := hb.map (Y.presheaf.map (homOfLE h).op).hom
  have hc : (homOfLE (le_top : D ≤ ⊤)).op =
      (homOfLE (Y.toRingedSpace.basicOpen_le s)).op ≫ (homOfLE h).op := Subsingleton.elim _ _
  rw [hc]
  erw [Functor.map_comp, CommRingCat.comp_apply]
  exact hm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.restrict_evalIntPolynomial {Y : Scheme.{u}} (D : Y.Opens) (x : Γ(Y, ⊤)) (g : ℤ[X]) :
    (Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g) =
      g.eval₂ (Int.castRingHom _) ((Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom x) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial, Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv (m : ℕ) : Option (ULift.{u} (Fin m)) ≃ ULift.{u} (Fin (m + 1)) :=
  ((Equiv.optionCongr Equiv.ulift).trans (finSuccEquiv m).symm).trans Equiv.ulift.symm

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv_none (m : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv.{u} m none = ⟨0⟩ := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv, finSuccEquiv_symm_none]

@[simp] theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv_some (m : ℕ) (i : ULift.{u} (Fin m)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv.{u} m (some i) = ⟨i.down.succ⟩ := by
  simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv, finSuccEquiv_symm_some]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_slice_coordinates_on_affine {V Y Y1 : Scheme.{u}} (a : Y ⟶ V) (m : ℕ) (β : ULift.{u} (Fin (m + 1)) → Γ(Y, ⊤))
    (hE : Etale (AffineSpace.homOfVector a β)) (g : ℤ[X]) (hg : g.Monic) (ι : Y1 ⟶ Y) [IsImmersion ι]
    (himg : ∀ x : Y, (∃ z, ι z = x) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g x)
    (hst : ∀ y1 : Y1, RingHom.ker (ι.stalkMap y1).hom =
      Ideal.span {(Y.presheaf.germ ⊤ (ι y1) trivial).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g)})
    (V1 : V.Opens) (hV1 : IsAffineOpen V1) (D : Y.Opens) (hD : IsAffineOpen D)
    (hDc : D ≤ ι.coborderRange) (hDa : D ≤ a ⁻¹ᵁ V1)
    (hDu : D ≤ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) (derivative g))) :
    IsAffineOpen (ι ⁻¹ᵁ D) ∧ RingHom.Etale (MvPolynomial.eval₂Hom
      ((ι ≫ a).appLE V1 (ι ⁻¹ᵁ D) (fun _ hz => hDa hz)).hom
      (fun i : Fin m => (Y1.presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ D ≤ ⊤)).op).hom (ι.appTop (β ⟨i.succ⟩)))) := by
  obtain ⟨hW, hsurj⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.isAffineOpen_preimage_and_surjective_appLE ι.coborderRange ι.liftCoborder ι ι.liftCoborder_ι D hD hDc
  have hker := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.ker_appLE_eq_span ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) (derivative g)) himg hst D hD hDu
  refine ⟨hW, ?_⟩
  have hφ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.ringHom_etale_of_etale_homOfVector a β hE V1 hV1 D hD hDa
  let φ' := (MvPolynomial.eval₂Hom (a.appLE V1 D hDa).hom
      (fun i => (Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom (β i))).comp
    (MvPolynomial.rename (R := Γ(V, V1)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv.{u} m)).toRingHom
  have hφ' : φ'.Etale :=
    RingHom.Etale.respectsIso.right _ (MvPolynomial.renameEquiv Γ(V, V1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.optionFinEquiv.{u} m)).toRingEquiv hφ
  have hX0 : φ' (MvPolynomial.X none) = (Y.presheaf.map (homOfLE (le_top : D ≤ ⊤)).op).hom (β ⟨0⟩) := by
    simp [φ']
  have hu : IsUnit ((derivative g).eval₂ (Int.castRingHom _) (φ' (MvPolynomial.X none))) := by
    rw [hX0, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.restrict_evalIntPolynomial]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.isUnit_restrict_of_le_basicOpen _ D hDu
  have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_quotient_mvPolynomial_of_simple_root φ' hφ' g hg hu
  rw [hX0, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.restrict_evalIntPolynomial] at h1
  let e := (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have h2 := RingHom.Etale.respectsIso.left _ e h1
  have h3 := RingHom.Etale.respectsIso.right _
    (MvPolynomial.renameEquiv Γ(V, V1) (Equiv.ulift.{u, 0} (α := Fin m)).symm).toRingEquiv h2
  convert h3 using 1
  apply MvPolynomial.ringHom_ext
  · intro r
    simp [φ', e]
    rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  · intro i
    simp [φ', e]
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE, Scheme.Hom.appTop,
      Scheme.Hom.app_eq_appLE]
    erw [Scheme.Hom.appLE_map]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.AffineSliceCoordinates
