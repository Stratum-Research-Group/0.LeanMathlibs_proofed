import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.EtaleCoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalizationSmoothness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.Perturbations
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRingMaps
open MvPolynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (γ : Fin n → ℕ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.exists_tiltPairRing_hom {O : Type u} [CommRing O] [IsLocalRing O] (τb τb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.ModPrime p S →+* O) (c : Fin n → O)
    (hc : ∀ i, c i ∈ IsLocalRing.maximalIdeal O)
    (hrel : ∀ i, τb' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) = τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (X i))) + τb (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.reduceModP (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.scaledMonomialInt C.xs γ i))) * c i) :
    ∃ ρB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairRing (p := p) C γ ⟶ CommRingCat.of O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.firstTiltHom (p := p) C γ ≫ ρB = CommRingCat.ofHom τb ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.secondTiltHom (p := p) C γ ≫ ρB = CommRingCat.ofHom τb' ∧ ∀ i, ρB.hom (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord (p := p) C γ i) = c i := by
  let ρP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n →+* O := eval₂Hom (τb.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.coordinateMap C)) c
  have hP : ∀ i, ρP (X i) ∈ IsLocalRing.maximalIdeal O := fun i => by simpa [ρP] using hc i
  let ρT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ →+* O := IsLocalization.Away.lift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.jacobianDet C.xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_jacobianDet C.xs γ ρP hP)
  have hT : ∀ a, ρT (algebraMap _ _ a) = ρP a := fun a => IsLocalization.Away.lift_eq _ _ a
  have hu : IsUnit (ρT (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.unitFactorProduct C.xs γ))) := by
    rw [hT]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.isUnit_unitFactorProduct C.xs γ ρP hP
  let ρD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ →+* O := IsLocalization.Away.lift _ hu
  have hD : ∀ a, ρD (algebraMap _ _ (algebraMap _ _ a)) = ρP a := fun a => by
    rw [IsLocalization.Away.lift_eq, hT]
  have w1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C ≫ CommRingCat.ofHom τb' = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ ≫ CommRingCat.ofHom ρD := by
    ext1
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.modP_ringHom_ext (p := p) _ _ (fun i => ?_)
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomLocalized, hD, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHom_reduceModP_X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedVariable]
    rw [hrel i]
    simp [ρP]
  let ρE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbedPushout (p := p) C γ ⟶ CommRingCat.of O := pushout.desc _ _ w1
  have w2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C ≫ CommRingCat.ofHom τb =
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomCat (p := p) C γ ≫ pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ)) ≫ ρE := by
    rw [Category.assoc, pushout.inr_desc]
    ext1
    ext a
    simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.constHomLocalized, hD, ρP]
  refine ⟨pushout.desc _ ρE w2, pushout.inl_desc _ _ _, ?_, fun i => ?_⟩
  · rw [Category.assoc, pushout.inr_desc, pushout.inl_desc]
  · have h1 : (pushout.inr _ _ ≫ pushout.desc (CommRingCat.ofHom τb) ρE w2) = ρE :=
      pushout.inr_desc _ _ _
    have h2 : (pushout.inr _ _ ≫ ρE) = CommRingCat.ofHom ρD := pushout.inr_desc _ _ _
    set y := algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.JacobianLocalization.{u} (p := p) C.xs γ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PerturbationLocalization.{u} (p := p) C.xs γ)
      (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.DoublePolynomialRing.{u} p n) _ (X i))
    have e1 := congrArg (fun φ => φ.hom ((pushout.inr (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.chartCoordHomCat (p := p) C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.perturbHomCat (p := p) C γ)).hom y)) h1
    have e2 := congrArg (fun φ => φ.hom y) h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at e1 e2
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.tiltPairCoord, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.localizedToTiltPairRing, CommRingCat.hom_comp, RingHom.comp_apply]
    refine e1.trans (e2.trans ?_)
    rw [CommRingCat.hom_ofHom, hD]
    simp [ρP]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltPointPairs.PairRingMaps
