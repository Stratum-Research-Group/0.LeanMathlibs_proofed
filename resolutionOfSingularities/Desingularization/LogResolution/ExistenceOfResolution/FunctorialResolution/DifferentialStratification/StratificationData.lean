import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection (V : Scheme.{u}) (I : V.IdealSheafData) (x : V) (a : V.presheaf.stalk x) : Prop :=
  ∃ (W : V.affineOpens) (hx : x ∈ W.1) (s : Γ(V, W.1)), s ∈ I.ideal W ∧ V.presheaf.germ W.1 x hx s = a

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.HasIndependentCotangents (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (c : ℕ) (x : V) : Prop :=
  ∃ e : Fin c → V.presheaf.stalk x, (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x (e i)) ∧
    ∀ (m : ℕ) (z : Fin m → V.presheaf.stalk x) (σ : {n : ι // x ∈ B n} → Fin m), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt V B x z σ →
      ∃ (S : Type u) (_ : CommRing S) (_ : IsLocalRing S) (φ : V.presheaf.stalk x →+* S), IsLocalHom φ ∧
        (∀ n, φ (z (σ n)) = 0) ∧ LinearIndependent (ResidueField S) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (φ (e i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IndependentCotangentsOnSupport (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.HasIndependentCotangents (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B U.Ifff Er.c x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
