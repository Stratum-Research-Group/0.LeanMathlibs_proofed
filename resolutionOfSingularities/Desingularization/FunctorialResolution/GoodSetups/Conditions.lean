import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.InvariantLocalIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.Conditions
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (𝔞 : Ideal Γ(W.variety.X, ⊤)) : Prop :=
  ∀ Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, 𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom

def _root_.Desingularization.FunctorialResolution.GoodSetups.AffineDomainShrinking : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (_ : IsDomain Γ(W.variety.X, ⊤)) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ),
      R.IsGenericUnresolvedPoint W w ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal

def _root_.Desingularization.FunctorialResolution.GoodSetups.BoundaryComponentsFinite : Prop :=
  ∀ (k : Type u) [Field k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s),
    ∃ (r : ℕ) (cidx : Fin r ↪ ℕ), ∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅

def _root_.Desingularization.FunctorialResolution.GoodSetups.PushedDivisorIdealsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X → IsDomain Γ(W.variety.X, ⊤) → ∀ 𝔞 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
    IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔞 → ∀ {r : ℕ} (cidx : Fin r ↪ ℕ), ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ 𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤),
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 ∧ ∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W (𝔡 D)

def _root_.Desingularization.FunctorialResolution.GoodSetups.BasePolynomialIdealExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X), IsDomain Γ(W.variety.X, ⊤) → ∀ w : W.variety.X, R.IsGenericUnresolvedPoint W w →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal → ∀ (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), Even d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 →
    IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔞 →
    (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W (𝔡 D)) → (∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) →
    ∃ 𝔟 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 d ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔟

def _root_.Desingularization.FunctorialResolution.GoodSetups.BaseTraceCentre : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X), IsDomain Γ(W.variety.X, ⊤) → ∀ w : W.variety.X, R.IsGenericUnresolvedPoint W w →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal → ∀ (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), Even d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 →
    IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔞 →
    (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W (𝔡 D)) → (∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) →
    ∃ 𝔧 : Ideal Γ(W.variety.X, ⊤), (∃ x ∈ 𝔧, x ∈ nonZeroDivisors Γ(W.variety.X, ⊤)) ∧
      (∀ a ∈ 𝔞, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 a)) [𝔮.IsPrime],
        ¬ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) _) ≤ 𝔮) →
        ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔮), 𝔧.map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime 𝔮)) =
          Ideal.span {g}) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) 𝔞 ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) ∧ (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔞 * 𝔧) (𝔡 D)) ∧
      (∃ N e : ℕ, (↑(𝔞 ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ^ e) : Set Γ(W.variety.X, ⊤)) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 * 𝔧) ∧
        (↑(𝔞 * 𝔧) : Set Γ(W.variety.X, ⊤)) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W)) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔧

end

end Desingularization.FunctorialResolution.GoodSetups.Conditions
