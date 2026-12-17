import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
namespace Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X)
    (J : (R.localStage W w).IdealSheafData) : Prop :=
  ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (ha : a.morphism y = w) (hb : b.morphism y = w),
    J.comap (R.localStageMapOfEq a y w ha) = J.comap (R.localStageMapOfEq b y w hb)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalizedBlowupCenterComparison : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X), R.IsGenericUnresolvedPoint W w → ∀ (K Lb I₀ : (R.localStage W w).IdealSheafData) (Xp : Scheme.{u})
    (π : Xp ⟶ R.localStage W w) [QuasiCompact π] [QuasiSeparated π] (KK : π.normalization.IdealSheafData),
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup π K → IsNowhereDense (K.support : Set (R.localStage W w)) →
    (∀ x : Xp, IsRegularLocalRing (Xp.presheaf.stalk x)) →
    _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (I₀.comap π) →
    _root_.Desingularization.SingleBlowup.BlowupResolutions.IsLocallyGeneratedByNonZeroDivisor (Lb.comap π.fromNormalization) →
    K.comap π.fromNormalization = Lb.comap π.fromNormalization * KK →
    (KK.support : Set π.normalization) ⊆ (π.fromNormalization ≫ R.localStageToSpecStalk W w) ⁻¹'
      {IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w)} →
    (∀ x : R.localStage W w, ¬ (IsDomain ((R.localStage W w).presheaf.stalk x) ∧
      IsIntegrallyClosed ((R.localStage W w).presheaf.stalk x)) → x ∈ I₀.support) →
    (I₀.support : Set (R.localStage W w)) = R.localStageToSpecStalk W w ⁻¹' {IsLocalRing.closedPoint (W.variety.X.presheaf.stalk w)} →
    _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w K → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w Lb → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w I₀ →
    ∃ J : (R.localStage W w).IdealSheafData, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π J ∧
      (J.support : Set (R.localStage W w)) = I₀.support ∧ _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w J

end

end Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
