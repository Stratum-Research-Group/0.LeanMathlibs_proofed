import Desingularization.LogResolution.AdditivePolynomials.DeckGroupAction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

def IsDeckDisplacementValue (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (a : Fin j → P) : Prop :=
  ∀ m (f : Y.O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj (δ₀ m - X m) → a m = Y.ξ f

def IsIsometricExtensionOfDeck (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (d : Y.Kj ≃+* Y.Kj) : Prop :=
  (∀ (f f' : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (x : Y.Kj), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g → (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) →
    (x : P) = Y.ξ f → (d x : P) = Y.ξ f') ∧
  (∀ x, ‖(d x : P) - x‖ ≤ displacement δ₀ * ‖x‖) ∧
  ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsDeckExtensionToLevelField : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
  ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricExtensionOfDeck Y δ₀ d
def DeckValuesEqualSameBlock : Prop := ForallDescentLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformProperties Y.S₀ hj →
  DeckTransformProperties Y.S hj → (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckDisplacementValue Y δ₀ a → SameBlock Y.S hj 0 a ∧ ‖a‖ = displacement δ₀) ∧
    ∀ a, SameBlock Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckDisplacementValue Y δ₀ a

end Desingularization.LogResolution.AnalyticFrames
