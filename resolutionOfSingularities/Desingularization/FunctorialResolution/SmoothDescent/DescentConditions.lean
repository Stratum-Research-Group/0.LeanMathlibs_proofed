import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.TowerRuleMaps
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

variable {k : Type u} [Field k] {s j : ℕ} (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)

def _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) {y : Y.variety.X} {ξ : X.variety.X} (hb : b.morphism y = ξ) (DX : R.LocalBlowupDatum X ξ)
    (DY : R.LocalBlowupDatum Y y) : Prop :=
  DX.center.comap (R.localStageMapOfEq b y ξ hb) = DY.center ∧
    ∀ (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMapOfEq b y ξ hb))) (m : ℕ),
      DX.lift (DY.proj ≫ R.localStageMapOfEq b y ξ hb) hc ⁻¹' DX.exceptional m = DY.exceptional m

def _root_.Desingularization.FunctorialResolution.SmoothDescent.InvariantOver {X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s} (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) {y : Y.variety.X} (D : R.LocalBlowupDatum Y y) : Prop :=
  ∀ (Z : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (z : Z.variety.X), R.IsGenericUnresolvedPoint Z z → ∀ (c d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Z Y) (hc : c.morphism z = y) (hd : d.morphism z = y),
    c.morphism ≫ b.morphism = d.morphism ≫ b.morphism →
    D.center.comap (R.localStageMapOfEq c z y hc) = D.center.comap (R.localStageMapOfEq d z y hd) ∧
    ∀ (W : Scheme.{u}) (g : W ⟶ R.localStage Z z)
      (hgc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap (g ≫ R.localStageMapOfEq c z y hc)))
      (hgd : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (D.center.comap (g ≫ R.localStageMapOfEq d z y hd))) (m : ℕ),
      D.lift _ hgc ⁻¹' D.exceptional m = D.lift _ hgd ⁻¹' D.exceptional m

def _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt : Prop :=
  ∀ (X₁ X₂ X₃ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom X₁ X₂) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom X₃ X₂) (ξ₁ : X₁.variety.X) (ξ₃ : X₃.variety.X),
    R.IsGenericUnresolvedPoint X₁ ξ₁ → R.IsGenericUnresolvedPoint X₃ ξ₃ → a.morphism ξ₁ = b.morphism ξ₃ →
    ∃ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (c : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X₁) (d : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X₃) (y : Y.variety.X),
      R.IsGenericUnresolvedPoint Y y ∧ c.morphism y = ξ₁ ∧ d.morphism y = ξ₃ ∧ c.morphism ≫ a.morphism = d.morphism ≫ b.morphism

def _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodPointsGenericAt : Prop :=
  ∀ (V W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (ξ : V.variety.X), a.morphism w = ξ → R.IsGenericUnresolvedPoint V ξ →
    ∀ D : R.LocalBlowupDatum W w, R.IsGoodLocalBlowup D → R.IsGenericUnresolvedPoint W w

def _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ D : R.LocalBlowupDatum Y y, R.IsGoodLocalBlowup D → _root_.Desingularization.FunctorialResolution.SmoothDescent.InvariantOver R b D →
    (D.center.map (R.localStageMapOfEq b y ξ hb)).comap (R.localStageMapOfEq b y ξ hb) = D.center

def _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ J : (R.localStage X ξ).IdealSheafData, (J.comap (R.localStageMapOfEq b y ξ hb)).map (R.localStageMapOfEq b y ξ hb) = J

def _root_.Desingularization.FunctorialResolution.SmoothDescent.BlowupMapSurjectiveAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ (DX : R.LocalBlowupDatum X ξ) (DY : R.LocalBlowupDatum Y y), DX.center.comap (R.localStageMapOfEq b y ξ hb) = DY.center →
    ∀ hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMapOfEq b y ξ hb)),
      Function.Surjective (DX.lift (DY.proj ≫ R.localStageMapOfEq b y ξ hb) hc)

def _root_.Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDivisorsDescendAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ (DX : R.LocalBlowupDatum X ξ) (DY : R.LocalBlowupDatum Y y), DX.center.comap (R.localStageMapOfEq b y ξ hb) = DY.center →
    R.IsGoodLocalBlowup DY → _root_.Desingularization.FunctorialResolution.SmoothDescent.InvariantOver R b DY →
    ∀ (hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (DX.center.comap (DY.proj ≫ R.localStageMapOfEq b y ξ hb))) (m : ℕ),
      DX.lift (DY.proj ≫ R.localStageMapOfEq b y ξ hb) hc ⁻¹' (DX.lift (DY.proj ≫ R.localStageMapOfEq b y ξ hb) hc '' DY.exceptional m) = DY.exceptional m

def _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ (DX : R.LocalBlowupDatum X ξ) (DY : R.LocalBlowupDatum Y y), _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R b hb DX DY → R.IsGoodLocalBlowup DX → R.IsGoodLocalBlowup DY

def _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodDescendsAt : Prop :=
  ∀ (X Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y X) (y : Y.variety.X) (ξ : X.variety.X) (hb : b.morphism y = ξ), R.IsGenericUnresolvedPoint Y y → R.IsGenericUnresolvedPoint X ξ →
    ∀ (DX : R.LocalBlowupDatum X ξ) (DY : R.LocalBlowupDatum Y y), _root_.Desingularization.FunctorialResolution.SmoothDescent.Compatible R b hb DX DY → R.IsGoodLocalBlowup DY → R.IsGoodLocalBlowup DX

end

section

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GenericSpansExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.GenericSpansExistAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodPointsGeneric : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodPointsGenericAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.TowerIdealsDescend : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.TowerIdealsDescendAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ComapMapFaithful : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.ComapMapFaithfulAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.BlowupMapSurjective : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.BlowupMapSurjectiveAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ExceptionalDivisorsDescend : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.ExceptionalDivisorsDescendAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodAscends : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodAscendsAt R

def _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.GoodDescends : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j),
    _root_.Desingularization.FunctorialResolution.SmoothDescent.GoodDescendsAt R

end

end

end Desingularization.FunctorialResolution.SmoothDescent.DescentConditions
