import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalizationSmoothness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_of_isIso {R T : CommRingCat.{u}} (e : R ⟶ T) [IsIso e] : e.hom.Smooth :=
  RingHom.Smooth.of_bijective (ConcreteCategory.bijective_of_isIso e)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inl {R T U : CommRingCat.{u}} (f : R ⟶ T) (g : R ⟶ U) (h : g.hom.Smooth) :
    (pushout.inl f g).hom.Smooth :=
  RingHom.Smooth.isStableUnderBaseChange.pushout_inl RingHom.Smooth.respectsIso f g h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inr {R T U : CommRingCat.{u}} (f : R ⟶ T) (g : R ⟶ U) (h : f.hom.Smooth) :
    (pushout.inr f g).hom.Smooth := by
  rw [← inl_comp_pushoutSymmetry_hom g f, CommRingCat.hom_comp]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inl g f h).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_of_isIso _)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) ⟶ CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) := CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) ⟶ CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ) :=
  CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomLocalized C.xs γ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomCat : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) ⟶ CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ) :=
  CommRingCat.ofHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomLocalized C.xs γ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedPushout : CommRingCat.{u} := pushout (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing : CommRingCat.{u} :=
  pushout (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomCat (p := p) C γ ≫ pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ))

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ := pushout.inl _ _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ :=
  pushout.inl (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ) ≫ pushout.inr _ _

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing : CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ :=
  pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ) ≫ pushout.inr _ _

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (i : Fin n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ :=
  (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing (p := p) C γ).hom (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ) _ (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _ (X i)))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_firstTiltHom (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom.Smooth := by
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inl _ _ ?_
  rw [CommRingCat.hom_comp]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_constHomLocalized C.xs γ).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inr _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_smooth C tb))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_secondTiltHom (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom.Smooth := by
  rw [CommRingCat.hom_comp]
  exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inl _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_perturbHomLocalized C.xs γ)).comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.smooth_pushout_inr _ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap_smooth C tb))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing_constHom (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomLocalized C.xs γ a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C a) := by
  have h := pushout.condition (f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C)
    (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomCat (p := p) C γ ≫ pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ))
  have := congrArg (fun φ => φ.hom a) h
  simpa using this.symm

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_chartCoordHom (a : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PolyModPrimeULift.{u} p n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C a) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomLocalized C.xs γ a) := by
  have h := pushout.condition (f := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (g := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ)
  have := congrArg (fun φ => (pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomCat (p := p) C γ ≫ pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ))).hom (φ.hom a)) h
  simpa using this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_chartCoordHom_X (i : Fin n) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) =
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt C.xs γ i))) *
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ i := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom_chartCoordHom, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing_constHom, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing_constHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord, ← RingHom.map_mul, ← RingHom.map_add]
  congr 1
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomLocalized, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomLocalized, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom_reduceModP_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable, RingHom.map_add, RingHom.map_mul]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_one_add_monomial_mul_tiltPairCoord (l : Fin n) (hl : l ∈ C.xs) :
    IsUnit (1 + (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ).hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt γ))) * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ l) := by
  have hu : IsUnit (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ)
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.unitFactorProduct C.xs γ))) := IsLocalization.Away.algebraMap_isUnit _
  have hd : algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ) (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _
      (1 + MvPolynomial.C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.monomialInt γ)) * X l)) ∣ algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ)
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.unitFactorProduct C.xs γ)) :=
    map_dvd _ (map_dvd _ (Finset.dvd_prod_of_mem _ hl))
  have hu2 := (isUnit_of_dvd_unit hd hu).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing (p := p) C γ).hom
  rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing_constHom, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord, ← RingHom.map_mul, ← RingHom.map_one (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing (p := p) C γ).hom, ← RingHom.map_add]
  convert hu2 using 2
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomLocalized, RingHom.comp_apply, RingHom.map_add, RingHom.map_mul, RingHom.map_one]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
