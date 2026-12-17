import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckAction
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top)

def valuationAt (δ₀ : Fin j → series j Y.P₀) (a : Fin j → P) : Prop :=
  ∀ m (f : Y.O), (f : series n Y.P₀) = chartLift hj (δ₀ m - X m) → a m = Y.ξ f

def BaseFieldExtension (δ₀ : Fin j → series j Y.P₀) (d : Y.Kj ≃+* Y.Kj) : Prop :=
  (∀ (f f' : Y.O) (g : series j Y.P₀) (x : Y.Kj), (f : series n Y.P₀) = chartLift hj g → (f' : series n Y.P₀) = chartLift hj (comparison δ₀ g) →
    (x : P) = Y.ξ f → (d x : P) = Y.ξ f') ∧
  (∀ x, ‖(d x : P) - x‖ ≤ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀ * ‖x‖) ∧
  ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def DeckExtension : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformationProperties Y.S₀ hj →
  ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, BaseFieldExtension Y δ₀ d

def deckCardinality : Prop := ExistsChartDatumEverywhere k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckTransformationProperties Y.S₀ hj →
  DeckTransformationProperties Y.S hj → (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → valuationAt Y δ₀ a → IsInSameBlock Y.S hj 0 a ∧ ‖a‖ = Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₀) ∧
    ∀ a, IsInSameBlock Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ valuationAt Y δ₀ a

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
