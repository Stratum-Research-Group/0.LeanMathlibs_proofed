import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.BasicOpenCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.AffineSliceCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SmoothAffineSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ReducedSections.ReducedOverSmooth
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SliceInheritance
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.presheaf_map_map_map (X : Scheme.{u}) {A B C D : X.Opensᵒᵖ} (p : A ⟶ B) (q : B ⟶ C) (r : C ⟶ D) (s : A ⟶ D)
    (x : X.presheaf.obj A) :
    (X.presheaf.map r).hom ((X.presheaf.map q).hom ((X.presheaf.map p).hom x)) = (X.presheaf.map s).hom x := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  congr 2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_slice_coordinates {V Y Y1 : Scheme.{u}} (a : Y ⟶ V) (m : ℕ) (β : ULift.{u} (Fin (m + 1)) → Γ(Y, ⊤))
    (hE : Etale (AffineSpace.homOfVector a β)) (g : ℤ[X]) (hg : g.Monic) (ι : Y1 ⟶ Y) [IsImmersion ι]
    (himg : ∀ x : Y, (∃ z, ι z = x) ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.IsOnSmoothSlice (β ⟨0⟩) g x)
    (hst : ∀ y1 : Y1, RingHom.ker (ι.stalkMap y1).hom =
      Ideal.span {(Y.presheaf.germ ⊤ (ι y1) trivial).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) g)}) :
    Etale (AffineSpace.homOfVector (ι ≫ a) (fun i : ULift.{u} (Fin m) => ι.appTop (β ⟨i.down.succ⟩))) := by
  have key : ∀ y1 : Y1, ∃ W : Y1.Opens, y1 ∈ W ∧
      Etale (W.ι ≫ AffineSpace.homOfVector (ι ≫ a) (fun i : ULift.{u} (Fin m) => ι.appTop (β ⟨i.down.succ⟩))) := by
    intro y1
    obtain ⟨_, ⟨V1, hV1, rfl⟩, hV1x, -⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (a (ι y1))) isOpen_univ
    have hx : ι y1 ∈ ι.coborderRange ⊓ a ⁻¹ᵁ V1 ⊓ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β ⟨0⟩) (derivative g)) :=
      ⟨⟨subset_coborder (Set.mem_range_self y1), hV1x⟩, ((himg _).mp ⟨y1, rfl⟩).2⟩
    obtain ⟨_, ⟨D, hD, rfl⟩, hxD, hDle⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open hx (TopologicalSpace.Opens.isOpen _)
    obtain ⟨hW, E⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_slice_coordinates_on_affine a m β hE g hg ι himg hst V1 hV1 D hD (fun _ h => (hDle h).1.1)
      (fun _ h => (hDle h).1.2) (fun _ h => (hDle h).2)
    have Eloc := RingHom.Etale.stableUnderComposition _ _ E
      (RingHom.etale_algebraMap.mpr (Algebra.Etale.of_isLocalizationAway (R := Γ(Y1, ι ⁻¹ᵁ D))
        (A := Localization.Away (1 : Γ(Y1, ι ⁻¹ᵁ D))) 1))
    have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.etale_basicOpen_homOfVector_of_ringHom_etale (ι ≫ a) V1 hV1 (ι ⁻¹ᵁ D) hW (fun _ hz => (hDle hz).1.2)
      (1 : Γ(Y1, ι ⁻¹ᵁ D)) _ Eloc
    refine ⟨Y1.basicOpen (1 : Γ(Y1, ι ⁻¹ᵁ D)), ?_, ?_⟩
    · rw [Scheme.basicOpen_of_isUnit Y1 isUnit_one]; exact hxD
    · rw [AffineSpace.comp_homOfVector]
      convert h using 2
      funext i
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CommonEtaleCoordinates.basicOpenCoordinates, Function.comp_apply, Scheme.Opens.ι_appTop, Scheme.Opens.topIso_inv]
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.presheaf_map_map_map Y1 _ _ _ _ _).symm
  choose W hW hE using key
  have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
  exact IsZariskiLocalAtSource.of_iSup_eq_top W
    (eq_top_iff.mpr fun y _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨y, hW y⟩) hE

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.slice_inherits_etale_coordinates : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceInheritsEtaleCoordinates.{u} := by
  intro V Y a b ha hb m β hEa hEb g hg Y1 ι hι himg hst
  let β1 : ULift.{u} (Fin m) → Γ(Y1, ⊤) := fun i => ι.appTop (β ⟨i.down.succ⟩)
  have Ea : Etale (AffineSpace.homOfVector (ι ≫ a) β1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_slice_coordinates a m β hEa g hg ι himg (fun y1 => (hst y1).2)
  have Eb : Etale (AffineSpace.homOfVector (ι ≫ b) β1) :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.etale_slice_coordinates b m β hEb g hg ι himg (fun y1 => (hst y1).2)
  have : Smooth (𝔸(ULift.{u} (Fin m); V.X) ↘ V.X) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.smooth_affineSpace_over _ _
  have Sa : Smooth (ι ≫ a) := by
    rw [← AffineSpace.homOfVector_over (ι ≫ a) β1]; infer_instance
  have Sb : Smooth (ι ≫ b) := by
    rw [← AffineSpace.homOfVector_over (ι ≫ b) β1]; infer_instance
  have : IsReduced V.X := V.reduced
  exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.reduced_of_smooth_over_reduced Y1 V.X (ι ≫ a), Sa, Sb, β1, Ea, Eb⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleSliceCoordinates.SliceInheritance
