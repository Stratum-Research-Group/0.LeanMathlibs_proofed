import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.SigmaHomogeneous (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ (Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s) (κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants) (δ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentExponents) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsSpecialFiberInput Tr κ δ E X →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant X.D.gY (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberGrading X δ) X.σ

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.GradedDomainCover : Prop :=
  ∀ (Y : Scheme.{u}) [IsLocallyNoetherian Y], (∀ y : Y, IsDomain (Y.presheaf.stalk y)) → ∀ g : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading Y, g.IsGradedCover →
    ∀ W ∈ g.St, ∀ y ∈ W.1, ∃ e ∈ g.wt W 0, y ∈ Y.basicOpen e ∧ IsDomain Γ(Y, Y.basicOpen e)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.NormalizedBlowupFractions : Prop :=
  ∀ (X W : Scheme.{u}) [IsLocallyNoetherian X], (∀ x : X, IsRegularLocalRing (X.presheaf.stalk x)) →
    ∀ (I : X.IdealSheafData) (σ : W ⟶ X), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup σ I → ∀ (U : X.affineOpens) (D : W.Opens) (hD : D ≤ σ ⁻¹ᵁ U.1),
      IsAffineOpen D → IsDomain Γ(W, D) → ∀ r : Γ(W, D), ∃ g₁ g₂ : Γ(X, U.1), W.presheaf.map (homOfLE hD).op (σ.app U.1 g₂) ≠ 0 ∧
        r * W.presheaf.map (homOfLE hD).op (σ.app U.1 g₂) = W.presheaf.map (homOfLE hD).op (σ.app U.1 g₁)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
