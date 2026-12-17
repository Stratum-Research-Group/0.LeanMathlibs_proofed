import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel {p : ℕ} [Fact p.Prime] (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t ∧ κ.IsAdmissible ∧ D.Er.r0 = κ.r0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetupHasJetExponent D.Er κ.h ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ D.Er D.U ∧
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup D.ν ⊤ ∧ D.φ ≫ D.ν ≫ D.Er.I.subschemeι = D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase ∧
  D.gN.IsGradedCover ∧ D.gY.IsGradedCover ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D.gN (D.ν ≫ D.Er.I.subschemeι) ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant D.gN D.gY D.φ ∧
  (∀ l : ℕ, D.gY.IsWeightIdeal (l : ℤ) (D.Il l))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.SupportNowhereDenseAlongDescent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E →
    ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D → IsNowhereDense (D.weightIdealProduct.support : Set D.U.Ifff.subscheme)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsFlatAlongDescent (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsAdmissibleConstantsViaJets Tr κ E →
    ∀ D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.IsDescentModel Tr κ E D → Flat ((D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase) ≫ D.Er.s)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentModel.Defs
