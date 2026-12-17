import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (Ω : Type u) [NormedField Ω]
  [IsUltrametricDist Ω] [Algebra k Ω]

def ExistsChartStableWithDistinguishedCoordinate : Prop := (∀ c : k, ‖algebraMap k Ω c‖ = ((vk c : ℝ≥0) : ℝ)) →
  ∀ (K₀ : IntermediateField k Ω) (j : ℕ) (T : Fin j → Ω), Algebra.EssFiniteType k K₀ →
  AlgebraicIndependent K₀ T → Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty K₀ → IsFull (normValuation Ω) (adjoinParams K₀ T) →
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (normValuation Ω) (adjoinParams K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → ParameterFamily (adjoinParams K₀ T) a), (∀ t, (FF t).HasGroupLaw) → (∀ i, ∃ t, (FF t).IsTorusAction K₀ T i) →
  ∀ (m : ℕ) (Ax : Fin m → Desingularization.SemistableReduction.LevelSubrings.CoordinateShift (adjoinParams K₀ T)) (γ : ℝ), 1 < γ →
  ∀ A, IsAffineModel (normValuation Ω) (adjoinParams K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinParams K₀ T ∧ ψ ≠ 0) →
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀ T) u))
    (FF' : Fin n → ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a) (Tor : Fin s → ParameterFamily (adjoinParams (adjoinParams K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (normValuation Ω) (adjoinParams (adjoinParams K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ t, (∀ f ∈ adjoinParams K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableUnder C a (FF' t).g) ∧
    (∀ i, (Tor i).IsTorusAction (adjoinParams K₀ T) u i ∧ IsStableUnder C a (Tor i).g) ∧
    ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
      (∀ t, 0 < t → ¬ (Ax l).FixesAtRadius t → (c (ℓ l) : ℝ) < t * γ) ∧
      ∀ τ', (Ax l).IsExtension le_sup_left u τ' →
        (∀ f : adjoinParams (adjoinParams K₀ T) u, (f : Ω) ∈ C.R → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) ∈ C.R) ∧
        (∀ i (f : adjoinParams (adjoinParams K₀ T) u), (f : Ω) = C.x i → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x i ∈ C.R) ∧
        (∀ f : adjoinParams (adjoinParams K₀ T) u, (f : Ω) = C.x0 → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x0 ∈ C.R) ∧
        ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinParams (adjoinParams K₀ T) u) (e : ℕ), 0 < e ∧
          (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u)‖ = 1) ∨
           (∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x i‖ = 1) ∨
           ((f : Ω) = C.x0 ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinParams (adjoinParams K₀ T) u) / C.x0‖ = 1)))

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
