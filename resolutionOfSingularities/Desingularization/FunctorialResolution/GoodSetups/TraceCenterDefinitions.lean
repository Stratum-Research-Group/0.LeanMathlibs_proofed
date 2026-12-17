import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
open AlgebraicGeometry CategoryTheory

universe u

section

section

variable {A : Type u} [CommRing A]

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal {B : Type u} [CommRing B] (J : Ideal B) : Ideal B :=
  Ideal.span {x | ∃ a ∈ J, ∃ y : FractionRing B,
    (∀ b ∈ J, ∃ c : B, y * algebraMap B (FractionRing B) b = algebraMap B (FractionRing B) c) ∧
    algebraMap B (FractionRing B) x = algebraMap B (FractionRing B) a * y}

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal {B : Type u} [CommRing B] [Algebra A B] {r : ℕ} (IS : Ideal A) (ID : Fin r → Ideal A)
    (I : Ideal A) : Ideal B :=
  IS.map (algebraMap A B) * (∏ D, _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal ((ID D).map (algebraMap A B))) * _root_.Desingularization.FunctorialResolution.GoodSetups.traceIdeal (I.map (algebraMap A B))

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal (𝔞 IS I : Ideal A) {r : ℕ} (ID : Fin r → Ideal A) (m : ℕ) : Ideal A :=
  ⨅ f ∈ 𝔞, (Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) f} ^ m *
    _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f) IS ID I).comap
      (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f))

end

def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterChartBound : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X → IsDomain Γ(W.variety.X, ⊤) → ∀ 𝔞 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
    IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) →
    ∀ {r : ℕ} (IS I : Ideal Γ(W.variety.X, ⊤)) (ID : Fin r → Ideal Γ(W.variety.X, ⊤)), ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ f ∈ 𝔞,
      Ideal.span {algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f) f} ^ m *
          _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f) IS ID I ≤
        (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 IS I ID m).map (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f))

def _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterCanonical : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X), IsDomain Γ(W.variety.X, ⊤) → ∀ 𝔞 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 →
    IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔞 →
    ∀ {r : ℕ} (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W (𝔡 D)) → ∀ m : ℕ,
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 m)

def _root_.Desingularization.FunctorialResolution.GoodSetups.InputIdealLocallyPrincipalOffCenter : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X), ∀ 𝔞 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 → ∀ f ∈ 𝔞,
    ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) [𝔓.IsPrime],
      ¬ ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map (algebraMap Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing Γ(W.variety.X, ⊤)) 𝔞 f)) ≤ 𝔓) →
      ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓),
        (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩).map (algebraMap Γ(W.variety.X, ⊤) (Localization.AtPrime 𝔓)) = Ideal.span {g}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IntegralClosureDetectedByCharts : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (𝔞 L : Ideal A) {n : ℕ} (c : Fin n → A), Ideal.span (Set.range c) = 𝔞 →
    𝔞 ≠ ⊥ → ∀ x : A, (∀ i, algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)) x ∈
      L.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 (c i)))) → x ∈ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet L

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
