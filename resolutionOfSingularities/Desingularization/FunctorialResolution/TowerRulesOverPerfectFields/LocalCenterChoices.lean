import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncPrincipalizationOverPerfectFields
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) : Type (u + 1) :=
  ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ → R.LocalBlowupDatum V ξ

section

variable {R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j} (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice.IsCanonical : Prop :=
  ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X) (ha : a.morphism w = ξ) (hw : R.IsGenericUnresolvedPoint W w)
    (hξ : R.IsGenericUnresolvedPoint V ξ),
    (J V ξ hξ).center.comap (R.localStageMapOfEq a w ξ ha) = (J W w hw).center ∧
    ∀ (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((J V ξ hξ).center.comap ((J W w hw).proj ≫ R.localStageMapOfEq a w ξ ha))) (m : ℕ),
      (⇑(Classical.choose ((J V ξ hξ).isBlowup.2 _ _ hc).exists : (J W w hw).blowupScheme ⟶ (J V ξ hξ).blowupScheme)) ⁻¹'
        (J V ξ hξ).exceptional m = (J W w hw).exceptional m

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice.IsAdmissible : Prop := ∀ (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X) (h : R.IsGenericUnresolvedPoint V ξ), R.IsGoodLocalBlowup (J V ξ h)

end

noncomputable def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) :
    ((R.tower V).Y j).IdealSheafData :=
  ⨅ ξ : {ξ : V.variety.X // R.IsGenericUnresolvedPoint V ξ}, Scheme.Hom.ker ((J V ξ.1 ξ.2).center.subschemeι ≫ R.localStageToStage V ξ.1)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPrefix (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (R' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s (j + 1))
    (c : ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, ((R.tower V).Y j).IdealSheafData) : Prop :=
  ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, ∃ e : ∀ i, i ≤ j → ((R'.tower V).Y i ≅ (R.tower V).Y i),
    (∀ i (hi : i ≤ j), (e i hi).hom ≫ (R.tower V).p i = (R'.tower V).p i) ∧
    (∀ i (hi : i < j), (R'.tower V).π i ≫ (e i hi.le).hom = (e (i + 1) hi).hom ≫ (R.tower V).π i) ∧
    (∀ i (hi : i < j), (R'.tower V).c i = ((R.tower V).c i).comap (e i hi.le).hom) ∧
    (∀ i (hi : i ≤ j) (n : ℕ), (R'.tower V).B i n = (e i hi).hom ⁻¹' (R.tower V).B i n) ∧
    (R'.tower V).c j = (c V).comap (e j le_rfl).hom

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant : Prop :=
  ∀ (X W : Scheme.{u}) (f : W ⟶ X), Smooth f → ∀ {ι : Type} (B : ι → Set X) (I : X.IdealSheafData) (w : W),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt W (fun n => f ⁻¹' B n) (I.comap f) w ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I (f w)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsStalkInvariant : Prop :=
  ∀ (X W : Scheme.{u}) [IsLocallyNoetherian X] [IsLocallyNoetherian W] (f : W ⟶ X) (w : W),
    IsIso (f.stalkMap w) → ∀ {ι : Type} (B : ι → Set X) (I : X.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt W (fun n => f ⁻¹' B n) (I.comap f) w ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I (f w)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ) (V W : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.Variety k)
    (f : W.X ⟶ V.X), Smooth f → f ≫ V.s = W.s → ∀ (B : Fin s → Set V.X) (I : V.X.IdealSheafData),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput B I → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsAdmissibleNormalCrossingsInput (fun n => f ⁻¹' B n) (I.comap f)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalChoiceExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.HasCanonicalLocalBlowups R → ∃ J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R, J.IsCanonical ∧ J.IsAdmissible

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerExtensionExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (J : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCenterChoice R), J.IsCanonical → J.IsAdmissible →
    ∃ R' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s (j + 1), _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.IsTowerPrefix R R' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.globalCenter R J) ∧
      ∀ V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, R'.unresolvedLocus V ⊆ R.unresolvedLocus V ∧ ∀ ξ : V.variety.X, R.IsGenericUnresolvedPoint V ξ → ξ ∉ R'.unresolvedLocus V

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsClosed (R.unresolvedLocus V)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialSingularImageEmptyInterior : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s 0) (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), interior (R.unresolvedLocus V) = ∅

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialTowerRuleExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s : ℕ), Nonempty (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s 0)

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.DescendingChainDimensionBound : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] [TopologicalSpace.NoetherianSpace X] [QuasiSober X] [T0Space X]
    (S : ℕ → Set X),
    (∀ j, IsClosed (S j)) → interior (S 0) = ∅ →
    (∀ j, S (j + 1) ⊆ S j ∧ ∀ ξ ∈ S j, (∀ x ∈ S j, x ⤳ ξ → x = ξ) → ξ ∉ S (j + 1)) →
    ∀ j : ℕ, topologicalKrullDim X ≤ (j : WithBot ℕ∞) → S j = ∅

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.PrincipalizationFromComponents : Prop :=
  _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.NormalCrossingsSmoothInvariant.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InputSmoothPullback.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalChoiceExists.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerExtensionExists.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.SingularImageClosed.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialSingularImageEmptyInterior.{u} → _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InitialTowerRuleExists.{u} →
    _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.DescendingChainDimensionBound.{u} → _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.FunctorialPrincipalizationOfLocalBlowups.{u}

end

end

end Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.LocalCenterChoices
