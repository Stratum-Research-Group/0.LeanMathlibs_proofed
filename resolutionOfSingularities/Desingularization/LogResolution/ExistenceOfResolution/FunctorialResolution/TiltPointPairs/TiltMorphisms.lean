import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ChartCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ZeroLocusAndClosedPoint
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.TiltMorphisms
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_spec_firstTiltHom (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : Smooth (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ)) :=
  HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_firstTiltHom C γ tb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_spec_secondTiltHom (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : Smooth (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ)) :=
  HasRingHomProperty.Spec_iff.2 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_secondTiltHom C γ tb)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairVariety [IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S)] (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) where
  X := Spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ)
  s := Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv ≫ tb.Vb.s
  reduced := by
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isReduced_tiltPairRing C γ tb
    infer_instance
  separated := by
    have := tb.Vb.separated
    infer_instance
  lft := by
    have := tb.Vb.lft
    haveI := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_spec_firstTiltHom C γ tb
    infer_instance
  qc := by
    have := tb.Vb.qc
    infer_instance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftZMod_ringHom_ext {T : Type u} [CommRing T] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p →+* T) : f = g := by
  have h : f.comp (ULift.ringEquiv.symm : ZMod p ≃+* ULift (ZMod p)).toRingHom =
      g.comp (ULift.ringEquiv.symm : ZMod p ≃+* ULift (ZMod p)).toRingHom := Subsingleton.elim _ _
  ext x
  exact congrArg (fun φ : ZMod p →+* T => φ x.down) h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.spec_secondTiltHom_comp_structureMap_eq (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) :
    Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ) ≫ tb.e.inv ≫ tb.Vb.s = Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv ≫ tb.Vb.s := by
  rw [← Spec.map_preimage (tb.e.inv ≫ tb.Vb.s), ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.uliftZMod_ringHom_ext _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_coord_eq_mul_unit (l : Fin n) (hl : l ∈ C.xs) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom (Ideal.Quotient.mk _ (C.coord l)) =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (Ideal.Quotient.mk _ (C.coord l)) *
      (1 + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt γ))) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ l) := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_chartCoordHom_X (p := p) C γ l
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_scaledMonomial] at h
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHom_monomial (p := p) C γ, h, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart.logCoordOrOne, if_pos hl, map_mul, map_mul]
  ring

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.preimage_colour_firstTiltHom_eq_secondTiltHom (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) {s : ℕ} (L : Fin s → Finset (Fin n)) (hL : ∀ m, L m ⊆ C.xs) (m : Fin s) :
    (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ) ≫ tb.e.inv).base ⁻¹' tb.colour C L m =
      (Spec.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ) ≫ tb.e.inv).base ⁻¹' tb.colour C L m := by
  have hinv : ∀ y, tb.e.hom (tb.e.inv y) = y := fun y => by
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  ext x
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt.colour, Set.mem_preimage, Set.mem_iUnion]
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hinv, hinv]
  refine exists_congr (fun l => exists_congr (fun hl => ?_))
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_tiltCoordZeroLocus_iff, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.mem_tiltCoordZeroLocus_iff]
  change (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom _ ∈ x.asIdeal ↔ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom _ ∈ x.asIdeal
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_coord_eq_mul_unit C γ l (hL m hl)]
  exact (Ideal.mul_unit_mem_iff_mem _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_one_add_monomial_mul_tiltPairCoord C γ l (hL m hl))).symm

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.TiltMorphisms
