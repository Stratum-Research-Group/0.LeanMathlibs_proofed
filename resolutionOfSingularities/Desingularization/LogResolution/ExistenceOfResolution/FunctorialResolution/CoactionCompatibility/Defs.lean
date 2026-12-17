import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.Defs
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.IsUpStableUnderEquivariantMaps (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) {X0 X Y : Scheme.{u}} (q : Er.EE ⟶ X0) (cX : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Y) (ι : Y ⟶ X)
    (f : X ⟶ Er.EE), cX.IsAdmissible → cY.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cX cY ι → cX.IsWeightedOver Er q f → cY.IsWeightedOver Er q (ι ≫ f)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.StandardOpensRefineAlongComparison (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p)
    (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LiftedRunConditions Tr κ E Er q t U → ∀ (Nu : Scheme.{u}) (ν : Nu ⟶ Er.I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν ⊤ →
    ∀ φ : U.Ifff.subscheme ⟶ Nu, φ ≫ ν ≫ Er.I.subschemeι = U.Ifff.subschemeι ≫ U.secondTowerToBase →
    ∀ cN : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction Nu, cN.IsAdmissible → cN.IsWeightedOver Er q (ν ≫ Er.I.subschemeι) →
    ∀ cW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction (U.T2.level κ.L').2.V, cW.IsAdmissible → cW.IsWeightedOver Er q U.secondTowerToBase →
    ∀ cY : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction U.Ifff.subscheme, cY.IsAdmissible → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant cW cY U.Ifff.subschemeι →
    ∀ W ∈ cN.charts, ∀ V ∈ cY.charts, ∀ y : U.Ifff.subscheme, y ∈ V.1 → φ y ∈ W.1 →
      ∃ V' ∈ cY.charts, y ∈ V'.1 ∧ V'.1 ≤ V.1 ∧ V'.1 ≤ φ ⁻¹ᵁ W.1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.Defs
