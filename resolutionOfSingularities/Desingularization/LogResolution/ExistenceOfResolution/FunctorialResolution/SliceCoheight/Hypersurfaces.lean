import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtaleInvariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalityTransfer
import Mathlib.AlgebraicGeometry.Morphisms.Flat
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.Hypersurfaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Polynomial Order

universe u

section

set_option backward.isDefEq.respectTransparency.types false in
instance _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.flat_affineSpace_structure (n : Type u) (S : Scheme.{u}) : Flat (AffineSpace n S ↘ S) :=
  MorphismProperty.pullback_fst _ _ <| by
  have := isIso_of_isTerminal specULiftZIsTerminal.{u} terminalIsTerminal (terminal.from _)
  rw [← terminal.comp_from (Spec.map (CommRingCat.ofHom (MvPolynomial.C : ULift.{u} ℤ →+* MvPolynomial n (ULift.{u} ℤ)))),
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat),
    HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (inferInstance : Module.Flat (ULift.{u} ℤ) (MvPolynomial n (ULift.{u} ℤ)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.eval₂_X_ne_zero_of_monic {K : Type u} [CommRing K] [Nontrivial K] {n : Type u} (i : n) {g : ℤ[X]} (hg : g.Monic) :
    g.eval₂ (Int.castRingHom (MvPolynomial n K)) (MvPolynomial.X i) ≠ 0 := by
  classical
  intro h
  let ψ : MvPolynomial n K →+* K[X] :=
    MvPolynomial.eval₂Hom Polynomial.C (fun j => if j = i then Polynomial.X else 0)
  have h1 := congrArg ψ h
  rw [Polynomial.hom_eval₂, map_zero] at h1
  have h2 : ψ (MvPolynomial.X i) = Polynomial.X := by simp [ψ]
  rw [h2, RingHom.ext_int (ψ.comp (Int.castRingHom _)) (Polynomial.C.comp (Int.castRingHom K)),
    ← Polynomial.eval₂_map, Polynomial.eval₂_C_X] at h1
  exact (hg.map (Int.castRingHom K)).ne_zero h1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_generalizingMap {P Q : Scheme.{u}} (f : P ⟶ Q) (hf : GeneralizingMap f) (x : P) :
    coheight (f x) ≤ coheight x := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_lifting (fun x : P => f x) (fun x w hw => ?_) x
  obtain ⟨h1, h2⟩ := lt_iff_le_not_ge.mp hw
  obtain ⟨z, hzx, rfl⟩ := hf h1
  refine ⟨z, lt_iff_le_not_ge.mpr ⟨hzx, fun h => h2 ?_⟩, rfl⟩
  exact Specializes.map h f.continuous

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.genericPoint_mem_basicOpen (R : CommRingCat.{u}) [IsDomain R] (n : Type u) (i : n) {g : ℤ[X]} (hg : g.Monic) :
    genericPoint (AffineSpace n (Spec R)) ∈
      (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) := by
  have hne : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g ≠ 0 := by
    intro h0
    have h1 : ((AffineSpace.SpecIso n R).inv.appTop).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) = 0 := by
      rw [h0, map_zero]
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.map_eval₂_intCast_hom, AffineSpace.SpecIso_inv_appTop_coord, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.map_eval₂_intCast_hom (Scheme.ΓSpecIso _).inv] at h1
    have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial n R))).inv.hom :=
      (Scheme.ΓSpecIso _).commRingCatIsoToRingEquiv.symm.injective
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.eval₂_X_ne_zero_of_monic i hg (hinj (h1.trans (map_zero _).symm))
  have hbo : (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) ≠ ⊥ :=
    (basicOpen_eq_bot_iff _).not.mpr hne
  rw [← SetLike.mem_coe, (genericPoint_spec (AffineSpace n (Spec R))).mem_open_set_iff (TopologicalSpace.Opens.isOpen _),
    Set.univ_inter]
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mp hbo

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_add_one_le_on_hypersurface : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightIncreasesOnHypersurface.{u} := by
  intro S n i g hg w hw
  let v := (AffineSpace n S ↘ S) w
  let ι := S.fromSpecResidueField v
  let M := AffineSpace.map n ι
  have hP := AffineSpace.isPullback_map (n := n) ι
  let s : Spec (S.residueField v) := IsLocalRing.closedPoint _
  obtain ⟨z, hz1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := AffineSpace n S ↘ S) (g := ι) w s
    (by rw [Scheme.fromSpecResidueField_apply])
  let u := hP.isoPullback.inv z
  have hu : M u = w := by
    rw [← hz1, ← Scheme.Hom.comp_apply, IsPullback.isoPullback_inv_fst]
  let η := genericPoint (AffineSpace n (Spec (S.residueField v)))
  have hηu : M η ⤳ w := hu ▸ (genericPoint_specializes u).map M.continuous
  have hηD : M η ∈ (AffineSpace n S).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord S i) g) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff, AffineSpace.map_appTop_coord]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.genericPoint_mem_basicOpen _ n i hg
  have hηv : (AffineSpace n S ↘ S) (M η) = v := by
    rw [← Scheme.Hom.comp_apply, AffineSpace.map_over, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hne : M η ≠ w := fun h => hw (h ▸ hηD)
  have h1 := coheight_add_one_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.lt_of_specializes_of_ne hηu hne)
  have h2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_of_generalizingMap (AffineSpace n S ↘ S) (Flat.generalizingMap _) (M η)
  rw [hηv] at h2
  exact (add_le_add h2 (le_refl 1)).trans h1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.Hypersurfaces
