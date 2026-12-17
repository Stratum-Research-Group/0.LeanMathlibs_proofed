import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullbackWeights.GradedHomConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.WeightZeroGeneration
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.LocallyGeneratedByWeightZero (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RulesAdmissible Tr → ∀ (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (D' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E'), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E D →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsDescentDatum Tr κ δ E' D' → ∀ (f' : D'.Er.EE ⟶ D.Er.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FiberPullback.IsLiftedPullbackMap f D D' f' → ∀ h : D'.Nu ⟶ D.Nu,
      h ≫ D.ν ≫ D.Er.I.subschemeι = D'.ν ≫ D'.Er.I.subschemeι ≫ f' →
    ∀ hY : D'.U.Ifff.subscheme ⟶ D.U.Ifff.subscheme, IsPullback hY D'.φ D.φ h →
      hY ≫ D.U.Ifff.subschemeι ≫ D.U.secondTowerToBase = D'.U.Ifff.subschemeι ≫ D'.U.secondTowerToBase ≫ f' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant D.gY D'.gY hY →
      ∀ x : D'.U.Ifff.subscheme, ∃ N ∈ D'.gY.St, ∃ W ∈ D.gY.St, ∃ hN : N.1 ≤ hY ⁻¹ᵁ W.1, x ∈ N.1 ∧
        ∀ c : Γ(D'.U.Ifff.subscheme, N.1), ∃ (n : ℕ) (a : Fin n → Γ(D.U.Ifff.subscheme, W.1))
          (b : Fin n → Γ(D'.U.Ifff.subscheme, N.1)), (∀ k, b k ∈ D'.gY.wt N 0) ∧
          c = ∑ k, (hY.appLE W.1 N.1 hN).hom (a k) * b k

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealPullbackComparison.WeightZeroGeneration
