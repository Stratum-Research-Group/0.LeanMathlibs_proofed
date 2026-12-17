import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.CotangentClasses
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (x : V) {m : ℕ} (z : Fin m → V.presheaf.stalk x)
    (σ : {n : ι // x ∈ B n} → Fin m) : Prop :=
  Ideal.span (Set.range z) = maximalIdeal _ ∧ ringKrullDim (V.presheaf.stalk x) = m ∧ Function.Injective σ ∧
    ∀ (n : {n : ι // x ∈ B n}) (x' : V) (h : x' ⤳ x),
      x' ∈ B n.1 ↔ ¬ IsUnit (V.presheaf.stalkSpecializes h (z (σ n)))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGenerators (V : Scheme.{u}) {ι : Type} (B : ι → Set V) (I : V.IdealSheafData) (x : V) : Prop :=
  ∃ (c : ℕ) (W : V.affineOpens) (e : Fin c → Γ(V, W.1)) (hx : x ∈ W.1),
    I.ideal W = Ideal.span (Set.range e) ∧
    ∀ (m : ℕ) (z : Fin m → V.presheaf.stalk x) (σ : {n : ι // x ∈ B n} → Fin m), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.IsCoordinateSystemAt V B x z σ →
      LinearIndependent (ResidueField (V.presheaf.stalk x))
        (fun k => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.cotangentClass (Sum.elim (fun n => z (σ n)) (fun i => V.presheaf.germ W.1 x hx (e i)) k))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGeneratorsAlongCenters (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U →
    ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.HasTransverseGenerators (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B U.Ifff x

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.TransverseGenerators
