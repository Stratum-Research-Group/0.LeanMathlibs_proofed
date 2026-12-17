import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.LayerOverField
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : ChartPredatum p ι t j} {hj : j ≤ n} {w₀ : Fin j → series j P}
  {E : FieldExtensionData k P} {L : FieldTower S₀ hj w₀ E}
noncomputable def TowerLayer.coordinate (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (a : Fin j → E'.Q) (f : L.O) : E'.Q :=
  evalAt (fun m : Fin n => if h : (m : ℕ) < j then a ⟨m, h⟩ else 0)
    (map (E'.i : E.Q →+* E'.Q) (Y.tayj ⟨L.ξ f, L.O_le f⟩))
end

variable (k : Type u) [Field k] (p : ℕ)

def lInftyDist : Prop :=
  ∀ (K₀ H : Type u) [NormedField K₀] [NormedField H] [IsUltrametricDist H] (φ : K₀ →+* H) (ι : Type) (r : ℕ)
    (x x' : ι → Fin r → K₀) (C : ℝ), (∀ y, ‖φ y‖ = ‖y‖) → (∀ I s, ‖x I s‖ ≤ C ∧ ‖x' I s‖ ≤ C) →
    (∀ (c : Fin r → K₀) (ρ : ℝ), (∀ I, ‖∑ s, c s * x I s‖ ≤ ρ) ↔ ∀ I, ‖∑ s, c s * x' I s‖ ≤ ρ) →
    ∀ (c : Fin r → H) (ρ : ℝ), (∀ I, ‖∑ s, c s * φ (x I s)‖ ≤ ρ) ↔ ∀ I, ‖∑ s, c s * φ (x' I s)‖ ≤ ρ

def blockCoeff : Prop := AllWeightedModels k p fun {K P _ _ _ _ _ _ n t j} hj S _ w => ∀ (E : FieldExtensionData k P) (L : FieldTower S hj w E)
  (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (S'' : ChartPredatum p (E'.i.comp L.η) t j), IsBaseChange Y.S E' S'' → ∀ a : Fin j → E'.Q, IsInDomain a →
  ∀ (r : ℕ) (c : Fin r → E'.Q) (h : Fin r → S''.M) (h₀ : Fin r → S.M) (f : (valuationVector n j →₀ ℕ) → Fin r → L.O),
    (∀ s, (h₀ s : K) = h s) → (∀ I s, (f I s : series n P) = chartLift hj (coordinateValuation hj (S.Φ (h₀ s)) I)) → ∀ ρ : ℝ, 0 ≤ ρ →
    (blockBound S'' hj a c h ≤ ρ ↔ ∀ I, ‖∑ s, c s * Y.coordinate E' a (f I s)‖ ≤ ρ)

def deckPoints : Prop := AllWeightedModels k p fun {_ P _ _ _ _ _ _ n _ j} hj S κ w => κ = .inv → DeckTransformationProperties S hj →
  ∀ (E : FieldExtensionData k P) (L : FieldTower S hj w E) (Y : TowerLayer L) (E' : FieldExtensionData k E.Q) (a a' : Fin j → E'.Q), IsInDomain a → IsInDomain a' →
  (∀ m, evalAt a (map (E'.i : E.Q →+* E'.Q) (Y.w m)) = evalAt a' (map (E'.i : E.Q →+* E'.Q) (Y.w m))) →
  ∃ δ, IsDeckTransformation S hj δ ∧ ∀ (g : series j P) (f f' : L.O), IsBounded g → (f : series n P) = chartLift hj g →
    (f' : series n P) = chartLift hj (comparison δ g) → Y.coordinate E' a' f = Y.coordinate E' a f'

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels
