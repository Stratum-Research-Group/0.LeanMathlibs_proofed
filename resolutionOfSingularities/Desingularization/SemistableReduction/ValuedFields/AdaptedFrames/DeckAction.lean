import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.AnalyticFrame
import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.SemistableModelProperties
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : UnitData k p η j) {M B₀ : IntermediateField k K} {m : ℕ} (H : NormalHull η M B₀ m)

def MovedSet (δ : U.AA ≃+* U.AA) (z z' : Fin m → P) : Prop :=
  ∀ (r : ℕ) (c : Fin r → U.AA) (h : Fin r → M), (∀ s, (c s : P) ∈ U.K') → ‖∑ s, (c s : P) * η (h s)‖ ≤ 1 →
    ‖∑ s, (c s : P) * evalAt z' (H.ex (h s)) - ∑ s, (δ (c s) : P) * evalAt z (H.ex (h s))‖ < 1

structure DeckAction where
  Γ : Subgroup (U.AA ≃+* U.AA)
  d : (U.AA ≃+* U.AA) → ℝ
  iso : ∀ δ ∈ Γ, ∀ y, ‖(δ y : P)‖ = ‖(y : P)‖
  isInvariant : ∀ δ ∈ Γ, ∀ g, δ ⟨η g, U.hL g⟩ = ⟨η g, U.hL g⟩
  d_lt : ∀ δ ∈ Γ, 0 ≤ d δ ∧ d δ < 1
  base : ∀ δ ∈ Γ, ∀ y : U.AA, (y : P) ∈ U.K' → (δ y : P) ∈ U.K' ∧ ‖(δ y : P) - y‖ ≤ d δ * ‖(y : P)‖
  d_eq : ∀ δ ∈ Γ, ∀ ρ : ℝ, 0 ≤ ρ → (d δ ≤ ρ ↔ ∀ (i) (y : U.AA), (y : P) = U.u i → ‖(δ y : P) - y‖ ≤ ρ)
  inf : (Γ : Set (U.AA ≃+* U.AA)).Infinite
  fin : ∀ ρ : ℝ, ρ < 1 → {δ | δ ∈ Γ ∧ d δ ≤ ρ}.Finite

def DeckAction.ActionClass (D : DeckAction U) : Prop :=
  (∀ z, (∀ l, ‖z l‖ ≤ 1) → IsNear (fun h : M => η h) (fun h => evalAt z (H.ex h)) → ∃ δ ∈ D.Γ, MovedSet U H δ 0 z) ∧
  (∀ δ ∈ D.Γ, ∃ z, (∀ l, ‖z l‖ ≤ 1) ∧ IsNear (fun h : M => η h) (fun h => evalAt z (H.ex h)) ∧ MovedSet U H δ 0 z) ∧
  ∀ δ ∈ D.Γ, MovedSet U H δ 0 0 → δ = 1
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : ChartDatum p η t j hj .top) (U : UnitData k p η j)

def Correspondence (δ : U.AA ≃+* U.AA) (δ₁ : Fin j → series j P) : Prop :=
  ∀ (c : U.AA) (x x' : Y.KKj), (c : P) ∈ U.K' → (x : P) = c → (x' : P) = δ c →
    comparison δ₁ (coordinateValuation hj (Y.tayj x) 0) = coordinateValuation hj (Y.tayj x') 0
def DeckCorrespondence (D : DeckAction U) : Prop :=
  (∀ δ ∈ D.Γ, ∃ δ₁, IsDeckTransformation Y.S hj δ₁ ∧ Correspondence Y U δ δ₁ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₁ = D.d δ) ∧
  ∀ δ₁, IsDeckTransformation Y.S hj δ₁ → ∃ δ ∈ D.Γ, Correspondence Y U δ δ₁ ∧ Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.supNorm δ₁ = D.d δ
end

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def AllMaximal (X : ∀ {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    [CharP P p] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n},
    ChartDatum p η t j hj .top → UnitData k p η j → Prop) : Prop :=
  ExistsChartDatumEverywhere k p .top fun {_ P _ _ _ _ _ η _ _ j hj} _ _ Y => ∀ [CharP P p], DeckTransformationProperties Y.S₀ hj → DeckTransformationProperties Y.S hj →
    ∀ (F : OrthogonalFrame Y.T.toReductionSetting) (U : UnitData k p η j), Nonempty (U.EquivData Y.T.toReductionSetting F) → X Y U

def ExistsDeckAction : Prop := AllMaximal k p fun {_ _ _ _ _ _ _ _ _ _ _ _ hj} Y U => ¬ FiniteDeckGroup Y.S₀ hj →
  ∃ D : DeckAction U, DeckCorrespondence Y U D
def DeckClass : Prop := AllMaximal k p fun Y U => ∀ D : DeckAction U, DeckCorrespondence Y U D → DeckAction.ActionClass U Y.Hj D
def IsFreeDeckAction : Prop := AllMaximal k p fun Y U => ∀ D : DeckAction U, DeckAction.ActionClass U Y.Hj D → DeckGroup U D.Γ
def DeckNormalizer : Prop := AllMaximal k p fun Y U => ∀ D : DeckAction U, DeckCorrespondence Y U D → DeckGroup U D.Γ → Nonempty (GroupActionData U)

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
