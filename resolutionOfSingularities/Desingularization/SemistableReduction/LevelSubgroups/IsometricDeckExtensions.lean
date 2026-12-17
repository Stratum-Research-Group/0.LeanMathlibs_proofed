import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupActions
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top)

def IsDeckValue (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (a : Fin j → P) : Prop :=
  ∀ m (f : Y.O), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = extendVars hj (δ₀ m - X m) → a m = Y.ξ f

def IsIsometricDeckExtension (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (d : Y.Kj ≃+* Y.Kj) : Prop :=
  (∀ (f f' : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (x : Y.Kj), (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = extendVars hj g → (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = extendVars hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) →
    (x : P) = Y.ξ f → (d x : P) = Y.ξ f') ∧
  (∀ x, ‖(d x : P) - x‖ ≤ displacementNorm δ₀ * ‖x‖) ∧
  ∀ (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M),
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ExistsDeckExtension : Prop := ForallLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckProperties Y.S₀ hj →
  ∀ δ₀, IsDeckTransformation Y.S₀ hj δ₀ → ∃ d, IsIsometricDeckExtension Y δ₀ d

def DeckValuesCharacterizeSameFiberNorm : Prop := ForallLevel k p .top fun {_ _ _ _ _ _ _ _ _ _ _ hj} _ _ Y => DeckProperties Y.S₀ hj →
  DeckProperties Y.S hj → (∀ δ₀ a, IsDeckTransformation Y.S₀ hj δ₀ → IsDeckValue Y δ₀ a → HasSameFiberSupNorms Y.S hj 0 a ∧ ‖a‖ = displacementNorm δ₀) ∧
    ∀ a, HasSameFiberSupNorms Y.S hj 0 a → ∃ δ₀, IsDeckTransformation Y.S₀ hj δ₀ ∧ IsDeckValue Y δ₀ a

end Desingularization.SemistableReduction.AnalyticFrames
