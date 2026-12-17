import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SlicingData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.FunctorialResolutionOverInt
import Mathlib.AlgebraicGeometry.Noetherian
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalityTransfer
open AlgebraicGeometry CategoryTheory Polynomial Order

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.map_eval₂_intCast_hom {R S : CommRingCat.{u}} (φ : R ⟶ S) (x : R) (g : ℤ[X]) :
    φ.hom (g.eval₂ (Int.castRingHom R) x) = g.eval₂ (Int.castRingHom S) (φ.hom x) := by
  rw [Polynomial.hom_eval₂, RingHom.ext_int (φ.hom.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff {P Q : Scheme.{u}} (f : P ⟶ Q) (x : Γ(Q, ⊤)) (g : ℤ[X]) (z : P) :
    f z ∈ Q.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g) ↔ z ∈ P.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (f.appTop x) g) := by
  have h := Scheme.preimage_basicOpen f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g)
  have h2 : f.app ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial x g) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (f.appTop x) g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.map_eval₂_intCast_hom (f.app ⊤) x g
  rw [h2] at h
  exact SetLike.ext_iff.mp h z

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.lt_of_specializes_of_ne {P : Scheme.{u}} {x y : P} (h : x ⤳ y) (hne : x ≠ y) : y < x :=
  lt_iff_le_not_ge.mpr ⟨h, fun h' => hne (h.antisymm h').eq⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_ne_top_of_isLocallyNoetherian {P : Scheme.{u}} [IsLocallyNoetherian P] (x : P) : coheight x ≠ ⊤ := by
  have h := ringKrullDim_stalk_eq_coheight x
  have hlt : ringKrullDim (P.presheaf.stalk x) < ⊤ := ringKrullDim_lt_top
  intro ht
  rw [h, ht] at hlt
  exact lt_irrefl _ hlt

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.false_of_add_one_add_one_le {x : ℕ∞} (hx : x ≠ ⊤) (h : x + 1 + 1 ≤ x + 1) : False := by
  lift x to ℕ using hx
  norm_cast at h
  omega

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.sliceMaximalityTransfers_of_coheight (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.EtalePreservesCoheight.{u}) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightIncreasesOnHypersurface.{u}) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.CoheightBoundOnMaximalHypersurfacePoints.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.SliceMaximalityTransfers.{u} := by
  intro p _ V Y a b m β ξ y hD
  obtain ⟨-, -, hca, hcb, -, -, hby, -, -⟩ := hD
  have := V.lft
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsLocallyNoetherian V.X := LocallyOfFiniteType.isLocallyNoetherian V.s
  refine ⟨0, fun g hg t hyt hat ht hmax => ?_⟩
  have hmon : g.Monic := hg.1
  have hfin : coheight ξ ≠ ⊤ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.coheight_ne_top_of_isLocallyNoetherian ξ
  let n := ULift.{u} (Fin (m + 1))
  let i0 : n := ⟨0⟩
  let c := AffineSpace.homOfVector a β
  let d := AffineSpace.homOfVector b β
  have hcπ : ∀ z, (AffineSpace n V.X ↘ V.X) (c z) = a z := fun z => by
    rw [← Scheme.Hom.comp_apply, AffineSpace.homOfVector_over]
  have hdπ : ∀ z, (AffineSpace n V.X ↘ V.X) (d z) = b z := fun z => by
    rw [← Scheme.Hom.comp_apply, AffineSpace.homOfVector_over]
  have hcF : ∀ z, c z ∈ (AffineSpace n V.X).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord V.X i0) g) ↔
      z ∈ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β i0) g) := fun z => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff, AffineSpace.homOfVector_appTop_coord]
  have hdF : ∀ z, d z ∈ (AffineSpace n V.X).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord V.X i0) g) ↔
      z ∈ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β i0) g) := fun z => by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.mem_basicOpen_evalIntPolynomial_iff, AffineSpace.homOfVector_appTop_coord]
  have hcmax : ∀ w : AffineSpace n V.X, (AffineSpace n V.X ↘ V.X) w = (AffineSpace n V.X ↘ V.X) (c t) →
      w ∉ (AffineSpace n V.X).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (AffineSpace.coord V.X i0) g) → w ⤳ c t → w = c t := by
    intro w hw hwF hws
    obtain ⟨z, hzt, rfl⟩ := Flat.generalizingMap c hws
    have hz : z = t := hmax z (by rw [← hcπ, hw, hcπ, hat])
      ⟨fun h => hwF ((hcF z).mpr h), hzt.mem_open (Y.X.basicOpen _).isOpen ht.2⟩ hzt
    rw [hz]
  have h1 : coheight t ≤ coheight ξ + 1 := by
    rw [← hE _ _ c hca t, ← hat, ← hcπ t]
    exact hL V.X n i0 g hmon (c t) (fun h => ht.1 ((hcF t).mp h)) hcmax
  have h2 : ∀ z, z ∉ Y.X.basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HypersurfaceSlices.evalIntPolynomial (β i0) g) → coheight (b z) + 1 ≤ coheight z := by
    intro z hz
    rw [← hE _ _ d hcb z, ← hdπ z]
    exact hG V.X n i0 g hmon (d z) (fun h => hz ((hdF z).mp h))
  have hξ : ξ ⤳ b t := hby ▸ hyt.map b.continuous
  have hbt : b t = ξ := by
    by_contra hne
    have h3 := coheight_add_one_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.lt_of_specializes_of_ne hξ (Ne.symm hne))
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.false_of_add_one_add_one_le hfin ((add_le_add h3 (le_refl 1)).trans ((h2 t ht.1).trans h1))
  refine ⟨hbt, fun z hbz hz hzt => ?_⟩
  by_contra hne
  have h3 := coheight_add_one_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.lt_of_specializes_of_ne hzt hne)
  have h4 := h2 z hz.1
  rw [hbz] at h4
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.false_of_add_one_add_one_le hfin ((add_le_add h4 (le_refl 1)).trans (h3.trans h1))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SliceCoheight.MaximalityTransfer
