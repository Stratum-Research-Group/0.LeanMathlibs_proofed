import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.AnalyticFrames
import Desingularization.SemistableReduction.OrthonormalFrames.OrthonormalFlag
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j) {M B₀ : IntermediateField k K} {m : ℕ} (H : PolydiscHull η M B₀ m)

def MovesResiduePoint (δ : U.AA ≃+* U.AA) (z z' : Fin m → P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → U.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ U.K') → ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
    ‖∑ s, (c s : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z' (H.ex (h s)) - ∑ s, (δ (c s) : P) * Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex (h s))‖ < 1

structure DeckGroupAction where
  Γ : Subgroup (U.AA ≃+* U.AA)
  d : (U.AA ≃+* U.AA) → ℝ
  iso : ∀ δ ∈ Γ, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  apply_embedding_eq : ∀ δ ∈ Γ, ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  d_lt : ∀ δ ∈ Γ, 0 ≤ d δ ∧ d δ < 1
  base : ∀ δ ∈ Γ, ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d δ * ‖(y : P)‖
  d_eq : ∀ δ ∈ Γ, ∀ ρ : ℝ, 0 ≤ ρ → (d δ ≤ ρ ↔ ∀ (i) (y : U.AA), (y : P) = U.u i → ‖(δ y : P) - y‖ ≤ ρ)
  inf : (Γ : Set (U.AA ≃+* U.AA)).Infinite
  fin : ∀ ρ : ℝ, ρ < 1 → {δ | δ ∈ Γ ∧ d δ ≤ ρ}.Finite

def DeckGroupAction.ResidueClassesAreDecks (D : DeckGroupAction U) : Prop :=
  (∀ z, (∀ l, ‖z l‖ ≤ 1) → Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex h)) → ∃ δ ∈ D.Γ, MovesResiduePoint U H δ 0 z) ∧
  (∀ δ ∈ D.Γ, ∃ z, (∀ l, ‖z l‖ ≤ 1) ∧ Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : M => η h) (fun h => Desingularization.NonarchimedeanAnalysis.evalTsum z (H.ex h)) ∧ MovesResiduePoint U H δ 0 z) ∧
  ∀ δ ∈ D.Γ, MovesResiduePoint U H δ 0 0 → δ = 1
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : LevelData p η t j hj .top) (U : FrameSetting k p η j)

def TaylorCorresponds (δ : U.AA ≃+* U.AA) (δ₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  ∀ (c : U.AA) (x x' : Y.KKj), (c : P) ∈ U.K' → (x : P) = c → (x' : P) = δ c →
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₁ (frameCoeff hj (Y.tayj x) 0) = frameCoeff hj (Y.tayj x') 0

def CorrespondsToDecks (D : DeckGroupAction U) : Prop :=
  (∀ δ ∈ D.Γ, ∃ δ₁, IsDeckTransformation Y.S hj δ₁ ∧ TaylorCorresponds Y U δ δ₁ ∧ displacementNorm δ₁ = D.d δ) ∧
  ∀ δ₁, IsDeckTransformation Y.S hj δ₁ → ∃ δ ∈ D.Γ, TaylorCorresponds Y U δ δ₁ ∧ displacementNorm δ₁ = D.d δ
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def ForallFullLevel (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n},
    LevelData p η t j hj .top → FrameSetting k p η j → Prop) : Prop :=
  ForallLevel k p .top fun {_ P _ _ _ _ _ η _ _ j hj} _ _ Y => ∀ [CharP P p], DeckProperties Y.S₀ hj → DeckProperties Y.S hj →
    ∀ (F : OrthonormalFlagFrame Y.T.toTangentSetting) (U : FrameSetting k p η j), Nonempty (U.DerivedFrom Y.T.toTangentSetting F) → X Y U

def ExistsDeckGroupAction : Prop := ForallFullLevel k p fun {_ _ _ _ _ _ _ _ _ _ _ _ hj} Y U => ¬ DeckTransformationsFinite Y.S₀ hj →
  ∃ D : DeckGroupAction U, CorrespondsToDecks Y U D

def ForallResidueClassesAreDecks : Prop := ForallFullLevel k p fun Y U => ∀ D : DeckGroupAction U, CorrespondsToDecks Y U D → DeckGroupAction.ResidueClassesAreDecks U Y.Hj D

def ForallDeckGroupOfResidueClasses : Prop := ForallFullLevel k p fun Y U => ∀ D : DeckGroupAction U, DeckGroupAction.ResidueClassesAreDecks U Y.Hj D → IsDeckGroup U D.Γ

def ExistsAdaptedSetOfDeckGroup : Prop := ForallFullLevel k p fun Y U => ∀ D : DeckGroupAction U, CorrespondsToDecks Y U D → IsDeckGroup U D.Γ → Nonempty (DeckGroupExhaustion U)

end Desingularization.SemistableReduction.AnalyticFrames
