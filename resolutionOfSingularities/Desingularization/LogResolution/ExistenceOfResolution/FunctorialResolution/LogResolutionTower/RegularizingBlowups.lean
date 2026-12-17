import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.FlatOverBase
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.Basic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RegularizingBlowups
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRegularizingCenterIdeal {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (J : E.EE.IdealSheafData) : Prop :=
  E.I ≤ J ∧ (J.support : Set E.EE) ⊆ E.EE.zeroLocus (U := ⊤) {E.T} ∧
    ∃ (B : Scheme.{u}) (π : B ⟶ E.I.subscheme), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π (J.comap E.I.subschemeι) ∧
      ∀ b : B, IsRegularLocalRing (B.presheaf.stalk b)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup (p : ℕ) [Fact p.Prime] : Prop :=
  ∀ eps : ℕ, ∃ (K : Type u) (Adm : K → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p → Prop) (J : K → ∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, E.EE.IdealSheafData),
    (∀ E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E.s → ∃ κ, Adm κ E) ∧
    (∀ (κ : K) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → Adm κ E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRegularizingCenterIdeal E (J κ E)) ∧
    ∀ (κ : K) (E E' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (f : E'.EE ⟶ E.EE), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFlatOverBase E' → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsSetupHom f → Surjective f →
      (∃ n ≤ eps, SmoothOfRelativeDimension n f) → _root_.Desingularization.LogResolution.ExistenceOfResolution.IsQuasiProjectiveOver E'.s → Adm κ E →
      J κ E' = (J κ E).comap f ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRegularizingCenterIdeal E' (J κ E')

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedFunctorialRegularizingBlowupOfPrincipalization : Prop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExistsFunctorialPrincipalizationWithNormalCrossings.{u} → ∀ (p : ℕ) [Fact p.Prime], _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup.{u} p

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.BoundedRegularizingBlowupOfWindowRules (p : ℕ) [Fact p.Prime] : Prop :=
  (∀ s : ℕ, ∃ T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsFunctorialLogResolutionTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ULiftZMod.{u} p) p s T ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.HasWindowIdealProperties T) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsBoundedFunctorialRegularizingBlowup.{u} p

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RegularizingBlowups
