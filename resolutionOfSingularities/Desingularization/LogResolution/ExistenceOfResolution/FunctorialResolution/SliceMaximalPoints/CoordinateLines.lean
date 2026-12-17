import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.ResidueField
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.CoordinateLines
open AlgebraicGeometry CategoryTheory Polynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_eval₂_intCast {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (g : ℤ[X]) (x : A) :
    φ (g.eval₂ (Int.castRingHom A) x) = g.eval₂ (Int.castRingHom B) (φ x) := by
  rw [Polynomial.hom_eval₂]
  congr 1
  exact RingHom.ext_int _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_globalSections_evalIntPolynomial {X Y : Scheme.{u}} (f : X ⟶ Y) (c : Γ(Y, ⊤)) (g : ℤ[X]) :
    f.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial c g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (f.appTop c) g :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_eval₂_intCast f.appTop.hom g c

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.mem_basicOpen_evalIntPolynomial_iff {X Y : Scheme.{u}} (f : X ⟶ Y) (c : Γ(Y, ⊤)) (g : ℤ[X]) (x : X) :
    x ∈ X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (f.appTop c) g) ↔ f x ∈ Y.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial c g) := by
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_globalSections_evalIntPolynomial, ← Scheme.preimage_basicOpen_top]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.eval₂_intCast_X {K : Type*} [CommRing K] (g : ℤ[X]) :
    g.eval₂ (Int.castRingHom K[X]) X = g.map (Int.castRingHom K) := by
  rw [show Int.castRingHom K[X] = C.comp (Int.castRingHom K) from RingHom.ext_int _ _,
    ← Polynomial.eval₂_map, Polynomial.eval₂_C_X]

variable {Y V : Scheme.{u}} (a : Y ⟶ V) {n : Type u} [DecidableEq n] (β : n → Γ(Y, ⊤)) (i0 : n)
  (K : CommRingCat.{u}) (s : Spec K ⟶ Y)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint (f : Γ(Y, ⊤)) : K := (Scheme.ΓSpecIso K).hom (s.appTop f)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLineVector : n → Γ(Spec (CommRingCat.of K[X]), ⊤) := fun i =>
  (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv (if i = i0 then X else C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i)))

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine : Spec (CommRingCat.of K[X]) ⟶ 𝔸(n; V) :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom (C : K →+* K[X])) ≫ s ≫ a) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLineVector β i0 K s)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint : Spec K ⟶ Spec (CommRingCat.of K[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0))))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine_comp_structure : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine a β i0 K s ≫ 𝔸(n; V) ↘ V = Spec.map (CommRingCat.ofHom (C : K →+* K[X])) ≫ s ≫ a :=
  AffineSpace.homOfVector_over _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint_comp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint β i0 K s ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine a β i0 K s = s ≫ AffineSpace.homOfVector a β := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine_comp_structure, Category.assoc, AffineSpace.homOfVector_over, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint, ← Category.assoc,
      ← Spec.map_comp]
    have : (CommRingCat.ofHom (C : K →+* K[X]) ≫
        CommRingCat.ofHom (Polynomial.evalRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0)))) = 𝟙 _ := by
      ext r; simp
    rw [this, Spec.map_id]
    exact Category.id_comp _
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine,
      AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLineVector, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLinePoint]
    have h1 : ∀ r : K[X], (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0))))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of K[X])).inv r) =
          (Scheme.ΓSpecIso K).inv (Polynomial.eval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0)) r) := fun r =>
      (congrArg (fun f => f.hom r)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.evalRingHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0)))))).symm
    refine (h1 _).trans ?_
    have h2 : Polynomial.eval (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i0)) (if i = i0 then X else C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i))) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint K s (β i) := by
      split_ifs with h
      · subst h; simp
      · simp
    rw [h2, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.valueAtPoint]
    exact ((Scheme.ΓSpecIso K).hom_inv_id_apply _)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine_mem_basicOpen_iff (g : ℤ[X]) (P : Spec (CommRingCat.of K[X])) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine a β i0 K s P ∈ (𝔸(n; V)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord V i0) g) ↔
      P ∈ PrimeSpectrum.basicOpen (g.map (Int.castRingHom K)) := by
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_globalSections_evalIntPolynomial, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLine,
    AffineSpace.homOfVector_appTop_coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.coordinateLineVector, if_pos rfl, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial]
  rw [show Polynomial.eval₂ (Int.castRingHom _) ((Scheme.ΓSpecIso (CommRingCat.of K[X])).inv X) g =
      (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv (g.eval₂ (Int.castRingHom K[X]) X) from
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.map_eval₂_intCast (Scheme.ΓSpecIso (CommRingCat.of K[X])).inv.hom g X).symm,
    basicOpen_eq_of_affine, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.eval₂_intCast_X]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceMaximalPoints.CoordinateLines
