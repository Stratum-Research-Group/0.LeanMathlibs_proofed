import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Defs
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.WeightZeroSectionsDescend (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    ∀ V ∈ X.D.gN.St, ∀ (U : E.EE.affineOpens) (h : V.1 = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D ⁻¹ᵁ U.1), ∀ s ∈ X.D.gN.wt V 0,
      ∃ t : Γ(E.EE, U.1), (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient X.D).appLE U.1 V.1 h.le t = s

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Defs
