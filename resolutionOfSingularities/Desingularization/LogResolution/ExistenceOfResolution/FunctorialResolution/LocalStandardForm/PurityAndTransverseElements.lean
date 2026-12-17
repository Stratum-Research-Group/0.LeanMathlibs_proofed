import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElements (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (c : ℕ) (x : V) : Prop :=
  ∃ (W : V.affineOpens) (hx : x ∈ W.1) (e : Fin c → Γ(V, W.1)), (∀ i, e i ∈ I.ideal W) ∧
    ∀ (m : ℕ) (z : Fin m → V.presheaf.stalk x) (σ : {n : ι // x ∈ B n} → Fin m), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt V B x z σ →
      LinearIndependent (ResidueField (V.presheaf.stalk x))
        (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (Sum.elim (fun n => z (σ n)) (fun i => V.presheaf.germ W.1 x hx (e i)) k))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElementsAlongCenters (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseElements (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B U.Ifff Er.c x

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureOfHeight (V : Scheme.{u}) (I : V.IdealSheafData) (c : ℕ) : Prop :=
  ∀ W : V.affineOpens, ∀ q ∈ (I.ideal W).minimalPrimes, q.height = c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureAlongCenters (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsPureOfHeight (U.T2.level κ.L').2.V U.Ifff Er.c

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IndependentElementsGenerateLocally : Prop :=
  ∀ (V : Scheme.{u}) [IsLocallyNoetherian V] (I : V.IdealSheafData) (c : ℕ) (x : V) (W : V.affineOpens)
    (hx : x ∈ W.1) (e : Fin c → Γ(V, W.1)), x ∈ (I.support : Set V) →
    (∀ q ∈ (I.ideal W).minimalPrimes, q.height = c) →
    IsRegularLocalRing (V.presheaf.stalk x) → (∀ i, e i ∈ I.ideal W) →
    LinearIndependent (ResidueField (V.presheaf.stalk x)) (fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (V.presheaf.germ W.1 x hx (e i))) →
    ∃ (W' : V.affineOpens) (hx' : x ∈ W'.1) (e' : Fin c → Γ(V, W'.1)),
      I.ideal W' = Ideal.span (Set.range e') ∧ ∀ i, V.presheaf.germ W'.1 x hx' (e' i) = V.presheaf.germ W.1 x hx (e i)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
