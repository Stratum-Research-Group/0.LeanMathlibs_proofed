import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.HeightBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalityTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.SpecHypersurfaces
open AlgebraicGeometry CategoryTheory Polynomial Order

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.iso_inv_hom_apply {P Q : Scheme.{u}} (e : P ≅ Q) (x : P) : e.inv (e.hom x) = x := by
  rw [← Scheme.Hom.comp_apply, e.hom_inv_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.iso_hom_inv_apply {P Q : Scheme.{u}} (e : P ≅ Q) (x : Q) : e.hom (e.inv x) = x := by
  rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.specIso_inv_mem_basicOpen_iff (R : CommRingCat.{u}) (n : Type u) (i : n) (g : ℤ[X])
    (q : Spec (CommRingCat.of (MvPolynomial n R))) :
    (AffineSpace.SpecIso n R).inv q ∈ (AffineSpace n (Spec R)).basicOpen
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) ↔
      g.eval₂ (Int.castRingHom _) (MvPolynomial.X i) ∉ q.asIdeal := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff, AffineSpace.SpecIso_inv_appTop_coord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.map_eval₂_intCast_hom,
    basicOpen_eq_of_affine]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.structure_specIso_inv_asIdeal (R : CommRingCat.{u}) (n : Type u) (q : Spec (CommRingCat.of (MvPolynomial n R))) :
    ((AffineSpace n (Spec R) ↘ Spec R) ((AffineSpace.SpecIso n R).inv q)).asIdeal =
      q.asIdeal.comap (algebraMap R (MvPolynomial n R)) := by
  rw [← Scheme.Hom.comp_apply, AffineSpace.SpecIso_inv_over]
  rfl

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_le_on_hypersurface_spec (R : CommRingCat.{u}) [IsNoetherianRing R] (n : Type u) [Finite n] (i : n) (g : ℤ[X])
    (w : AffineSpace n (Spec R))
    (hw : w ∉ (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g))
    (hmax : ∀ w' : AffineSpace n (Spec R),
      (AffineSpace n (Spec R) ↘ Spec R) w' = (AffineSpace n (Spec R) ↘ Spec R) w →
      w' ∉ (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) →
        w' ⤳ w → w' = w) :
    coheight w ≤ coheight ((AffineSpace n (Spec R) ↘ Spec R) w) + 1 := by
  let e := AffineSpace.SpecIso n R
  have hw' : e.inv (e.hom w) = w := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.iso_inv_hom_apply e w
  have h1 : coheight w = (e.hom w).asIdeal.height := by
    rw [idealHeight_eq_coheight, coheight_eq_of_isOpenImmersion]
  have h2 : coheight ((AffineSpace n (Spec R) ↘ Spec R) w) =
      ((e.hom w).asIdeal.comap (algebraMap R (MvPolynomial n R))).height := by
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.structure_specIso_inv_asIdeal, idealHeight_eq_coheight, hw']
  rw [h1, h2]
  have hfP : g.eval₂ (Int.castRingHom (MvPolynomial n R)) (MvPolynomial.X i) ∈
      ((e.hom w).asIdeal : Ideal (MvPolynomial n R)) := by
    by_contra h
    exact hw (hw' ▸ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.specIso_inv_mem_basicOpen_iff R n i g (e.hom w)).mpr h)
  have : ((e.hom w).asIdeal : Ideal (MvPolynomial n R)).IsPrime := (e.hom w).isPrime
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.height_le_comap_height_add_one _ ((e.hom w).asIdeal : Ideal (MvPolynomial n R)) hfP (fun Q hQ hQP hQo hfQ => ?_)
  let q : Spec (CommRingCat.of (MvPolynomial n R)) := ⟨Q, hQ⟩
  have hext : ∀ x y : Spec R, x.asIdeal = y.asIdeal → x = y := fun x y h => PrimeSpectrum.ext h
  have hπ : (AffineSpace n (Spec R) ↘ Spec R) (e.inv q) = (AffineSpace n (Spec R) ↘ Spec R) w := by
    apply hext
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.structure_specIso_inv_asIdeal, ← hw', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.structure_specIso_inv_asIdeal]
    exact hQo
  have hD : e.inv q ∉ (AffineSpace n (Spec R)).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord (Spec R) i) g) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.specIso_inv_mem_basicOpen_iff]
    exact fun h => h hfQ
  have hsp : e.inv q ⤳ w := by
    rw [← hw']
    exact ((PrimeSpectrum.le_iff_specializes q (e.hom w)).mp hQP).map e.inv.continuous
  have hq := hmax _ hπ hD hsp
  have hq2 : q = e.hom w := by rw [← hq, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.iso_hom_inv_apply]
  exact congrArg PrimeSpectrum.asIdeal hq2

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.SpecHypersurfaces
