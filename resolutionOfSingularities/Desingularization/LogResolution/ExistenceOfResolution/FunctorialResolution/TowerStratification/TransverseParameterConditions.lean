import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) (n : ι) (a : V.presheaf.stalk x) : Prop :=
  ∀ (x' : V) (h : x' ⤳ x), x' ∈ B n → ¬ IsUnit (V.presheaf.stalkSpecializes h a)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasIndependentCotangentImages (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : IsLocalRing S) (φ : V.presheaf.stalk x →+* S), IsLocalHom φ ∧
    (∀ n, x ∈ B n → ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.VanishesOnColour V B x n a → φ a = 0) ∧
    LinearIndependent (ResidueField S) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (φ (e i)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasSaturatingMultiplier (V : Scheme.{u}) (I : V.IdealSheafData) (t : Γ(V, ⊤)) (x : V) {c : ℕ} (e : Fin c → V.presheaf.stalk x) :
    Prop :=
  ∃ a : V.presheaf.stalk x, (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IsGermOfIdealSection V I x (a * e i)) ∧
    ∃ k : ℕ, V.presheaf.germ ⊤ x trivial t ^ k ∈ Ideal.span {a}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SecondTowerComapIsEffectiveCartier (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L'))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.ExistsSaturatedTransverseParameters (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (U.I2.comap (U.T2.toBase κ.L')) →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      ∃ e : Fin Er.c → (U.T2.level κ.L').2.V.presheaf.stalk x,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasSaturatingMultiplier (U.T2.level κ.L').2.V (Er.I.comap U.secondTowerToBase) (U.secondTowerToBase.appTop Er.T') x e ∧
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.HasIndependentCotangentImages (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B x e

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
