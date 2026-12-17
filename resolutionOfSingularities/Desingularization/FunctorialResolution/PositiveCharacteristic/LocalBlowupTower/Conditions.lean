import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Defs
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExtendedIdealInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X →
    ∀ (w : W.variety.X) (𝔟 : Ideal Γ(W.variety.X, ⊤)),
    (∀ Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom) →
    _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.extendedIdeal R W w 𝔟)

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.SingularIdealCanonical : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X → IsAffine Y.variety.X → ∀ b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b.morphism.appTop.hom = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R Y

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.FirstStageExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ)
    (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W) n mc gens par col NC →
    ∃ (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
      (c0 : Γ(W.variety.X, ⊤)) (e : ∀ i, i < mc n → (Spec (CommRingCat.of (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i)) ⟶ Z)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsFirstStage R W hW w 𝔞 (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) Nj Z ν σ K2 KK₀ n' c0 e

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsGood : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ)
    (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W) n mc gens par col NC →
    ∀ (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
      (c0 : Γ(W.variety.X, ⊤)) (e : ∀ i, i < mc n → (Spec (CommRingCat.of (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i)) ⟶ Z)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsFirstStage R W hW w 𝔞 (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) Nj Z ν σ K2 KK₀ n' c0 e →
    ∀ (J : (R.localStage W w).IdealSheafData) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J), (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w →
      (∀ c, IsClosed ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).exceptional c)) ∧
      (⋃ c, (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).exceptional c) = (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).proj ⁻¹' (J.support : Set (R.localStage W w)) ∧
      ∀ b : (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).blowupScheme, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).blowupScheme (R.localColors (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ))
        (W.ideal.comap ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).proj ≫ R.localStageToStage W w ≫ (R.tower W).p j)) b

def _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.ExceptionalColorsInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤)) (n : ℕ)
    (mc : ℕ → ℕ)
    (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (col : ℕ → ℕ ⊕ ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (NC : Finset (ℕ ⊕ ℕ)),
    _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsChartChain R W hW w 𝔞 (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u} k s j R W) n mc gens par col NC →
    ∀ (Nj Z : Scheme.{u}) (ν : Nj ⟶ (R.tower W).Y j) (σ : Z ⟶ Nj) (K2 KK₀ : Nj.IdealSheafData) (n' : ℕ)
      (c0 : Γ(W.variety.X, ⊤)) (e : ∀ i, i < mc n → (Spec (CommRingCat.of (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i)) ⟶ Z)),
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.IsFirstStage R W hW w 𝔞 (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) Nj Z ν σ K2 KK₀ n' c0 e →
    ∀ (J : (R.localStage W w).IdealSheafData) (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.chartPullbackToLocalStage R W w ν σ) J), (J.support : Set (R.localStage W w)) = _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.closedFiber R W w →
    _root_.Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.IsInvariantLocalIdeal R W w J →
    ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y → ∀ (a b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W) (ha : a.morphism y = w) (hb : b.morphism y = w)
      (T : Scheme.{u}) (g : T ⟶ R.localStage Y y)
      (hga : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (g ≫ R.localStageMapOfEq a y w ha)))
      (hgb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor (J.comap (g ≫ R.localStageMapOfEq b y w hb))) (c : ℕ),
      (⇑(Classical.choose ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).isBlowup.2 T _ hga).exists : T ⟶ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).blowupScheme)) ⁻¹' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).exceptional c =
        (⇑(Classical.choose ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).isBlowup.2 T _ hgb).exists : T ⟶ (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).blowupScheme)) ⁻¹' (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.localBlowupDatum R W w ν σ (mc n) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n) col NC e J hJ).exceptional c

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.LocalBlowupTower.Conditions
