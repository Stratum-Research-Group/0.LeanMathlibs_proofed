import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.PurelyInseparableApproximation.OrthonormalFlagBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)

def ResiduePointMovedBy (δ : U.AA ≃+* U.AA) (z z' : Fin m → P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → U.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ U.K') → ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
    ‖∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z' (H.ex (h s)) - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex (h s))‖ < 1

structure DeckGroupAction where
  Γ : Subgroup (U.AA ≃+* U.AA)
  d : (U.AA ≃+* U.AA) → ℝ
  iso : ∀ δ ∈ Γ, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  fixes_embedding : ∀ δ ∈ Γ, ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  d_lt : ∀ δ ∈ Γ, 0 ≤ d δ ∧ d δ < 1
  base : ∀ δ ∈ Γ, ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d δ * ‖(y : P)‖
  d_eq : ∀ δ ∈ Γ, ∀ ρ : ℝ, 0 ≤ ρ → (d δ ≤ ρ ↔ ∀ (i) (y : U.AA), (y : P) = U.u i → ‖(δ y : P) - y‖ ≤ ρ)
  inf : (Γ : Set (U.AA ≃+* U.AA)).Infinite
  fin : ∀ ρ : ℝ, ρ < 1 → {δ | δ ∈ Γ ∧ d δ ≤ ρ}.Finite

def DeckGroupAction.BlockClassesAreDecks (D : DeckGroupAction U) : Prop :=
  (∀ z, (∀ l, ‖z l‖ ≤ 1) → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex h)) → ∃ δ ∈ D.Γ, ResiduePointMovedBy U H δ 0 z) ∧
  (∀ δ ∈ D.Γ, ∃ z, (∀ l, ‖z l‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex h)) ∧ ResiduePointMovedBy U H δ 0 z) ∧
  ∀ δ ∈ D.Γ, ResiduePointMovedBy U H δ 0 0 → δ = 1
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top) (U : FramedSeriesSetting k p η j)

def IsTaylorExpansionOfDeck (δ : U.AA ≃+* U.AA) (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ (c : U.AA) (x x' : Y.KKj), (c : P) ∈ U.K' → (x : P) = c → (x' : P) = δ c →
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (fiberCoeff hj (Y.tayj x) 0) = fiberCoeff hj (Y.tayj x') 0

def IsDeckCorrespondence (D : DeckGroupAction U) : Prop :=
  (∀ δ ∈ D.Γ, ∃ δ₁, IsDeckTransformation Y.S hj δ₁ ∧ IsTaylorExpansionOfDeck Y U δ δ₁ ∧ displacement δ₁ = D.d δ) ∧
  ∀ δ₁, IsDeckTransformation Y.S hj δ₁ → ∃ δ ∈ D.Γ, IsTaylorExpansionOfDeck Y U δ δ₁ ∧ displacement δ₁ = D.d δ
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ForallWholeDescentLevelWithFrame (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n},
    DescentLevel p η t j hj .top → FramedSeriesSetting k p η j → Prop) : Prop :=
  ForallDescentLevel k p .top fun {_ P _ _ _ _ _ _ _ η _ _ j hj} _ _ Y => ∀ [CharP P p], DeckTransformProperties Y.S₀ hj → DeckTransformProperties Y.S hj →
    ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (U : FramedSeriesSetting k p η j), Nonempty (U.BuiltFrom Y.T.toUltrametricSetting F) → X Y U

def ExistsDeckGroupActionOfInfinite : Prop := ForallWholeDescentLevelWithFrame k p fun {_ _ _ _ _ _ _ _ _ _ _ _ hj} Y U => ¬ DeckTransformationsFinite Y.S₀ hj →
  ∃ D : DeckGroupAction U, IsDeckCorrespondence Y U D

def DeckGroupActionClassifiesBlock : Prop := ForallWholeDescentLevelWithFrame k p fun Y U => ∀ D : DeckGroupAction U, IsDeckCorrespondence Y U D → DeckGroupAction.BlockClassesAreDecks U Y.Hj D

def DeckGroupOfBlockClassification : Prop := ForallWholeDescentLevelWithFrame k p fun Y U => ∀ D : DeckGroupAction U, DeckGroupAction.BlockClassesAreDecks U Y.Hj D → IsDeckGroup U D.Γ

def NonemptyOfDeckGroup : Prop := ForallWholeDescentLevelWithFrame k p fun Y U => ∀ D : DeckGroupAction U, IsDeckCorrespondence Y U D → IsDeckGroup U D.Γ → Nonempty (InfiniteDeckTower U)

end Desingularization.LogResolution.AnalyticFrames
