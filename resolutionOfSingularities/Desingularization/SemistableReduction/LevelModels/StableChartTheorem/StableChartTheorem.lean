import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.FramedRing
import Desingularization.SemistableReduction.LevelModels.StableChartTheorem.ChartLifting.EmbeddedLocalUniformizationDefs
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

structure IsAmbientField {kk : Type u} [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra g.Eb Ω] : Prop where
  compat : ∀ c : g.Eb, ‖algebraMap g.Eb Ω c‖ = ((g.vE c : ℝ≥0) : ℝ)
  algc : IsAlgClosed Ω
  cpl : Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.IsCompleteValuation (normValuation Ω)
  ext : ∀ (L : IntermediateField g.Eb Ω), Algebra.trdeg g.Eb L < Cardinal.aleph0 → ∀ σ : L →ₐ[g.Eb] Ω,
    (∀ z : L, ‖σ z‖ = ‖(z : Ω)‖) → ∃ j : Ω ≃ₐ[g.Eb] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ z : L, j z = σ z
  gauss : ∀ (L : IntermediateField g.Eb Ω), Algebra.trdeg g.Eb L < Cardinal.aleph0 → ∀ (n : ℕ) (r : Fin n → ℝ≥0),
    (∀ i, 0 < r i) → ∃ b : Fin n → Ω, IsGaussTuple L.val b r

def ExistsStableChartOverGaussExtension {kk : Type u} [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω]
    (K₀ : IntermediateField g.Eb Ω) {j : ℕ} (T : Fin j → Ω) : Prop :=
  ∀ (N : ℕ) (a : Fin N → Ω), 0 < N → IsGaussTuple (adjoinRange K₀ T).val a 1 →
  ∀ (n : ℕ) (FF : Fin n → IsometricFamily (adjoinRange K₀ T) a), (∀ t, (FF t).IsGroupLaw) → (∀ i, ∃ t, (FF t).IsTorus K₀ T i) →
  ∀ (m : ℕ) (Ax : Fin m → CoordinateShift (adjoinRange K₀ T)) (γ : ℝ), 1 < γ →
  ∀ A, IsAffineModel (normValuation Ω) (adjoinRange K₀ T) A → ∀ Ψ : Finset Ω, (∀ ψ ∈ Ψ, ψ ∈ adjoinRange K₀ T ∧ ψ ≠ 0) →
  ∃ (s : ℕ) (u : Fin s → Ω) (c : Fin s → ℝ≥0) (ℓ : Fin m → Fin s) (C : ValuationChart (normValuation Ω) (adjoinRange (adjoinRange K₀ T) u))
    (FF' : Fin n → IsometricFamily (adjoinRange (adjoinRange K₀ T) u) a) (Tor : Fin s → IsometricFamily (adjoinRange (adjoinRange K₀ T) u) a),
    (∀ i, 0 < c i ∧ c i < 1) ∧ IsGaussTuple (adjoinRange (adjoinRange K₀ T) a).val u c ∧
    C.HasMonomialDenominatorsOver (A ⊔ Algebra.adjoin (groundValuationRing g.Eb (normValuation Ω)) (Set.range u)) ∧ (∀ ψ ∈ Ψ, C.IsAdaptedMonomial ψ) ∧ (∀ i, C.IsAdaptedMonomial (u i)) ∧
    (∀ t, (∀ f ∈ adjoinRange K₀ T, (FF' t).g f = (FF t).g f) ∧ (∀ i, (FF' t).g (u i) = u i) ∧ IsStableUnder C a (FF' t).g) ∧
    (∀ i, (Tor i).IsTorus (adjoinRange K₀ T) u i ∧ IsStableUnder C a (Tor i).g) ∧
    ∀ l, (c (ℓ l) : ℝ) ≤ (Ax l).cap ∧
      (∀ t, 0 < t → ¬ (Ax l).FixesAtRadius t → (c (ℓ l) : ℝ) < t * γ) ∧
      ∀ τ', (Ax l).IsExtension le_sup_left u τ' →
        (∀ f : adjoinRange (adjoinRange K₀ T) u, (f : Ω) ∈ C.R → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) ∈ C.R) ∧
        (∀ i (f : adjoinRange (adjoinRange K₀ T) u), (f : Ω) = C.x i → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x i ∈ C.R) ∧
        (∀ f : adjoinRange (adjoinRange K₀ T) u, (f : Ω) = C.x0 → ∀ e,
          u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x0 ∈ C.R) ∧
        ((c (ℓ l) : ℝ) < (Ax l).cap → ∃ (f : adjoinRange (adjoinRange K₀ T) u) (e : ℕ), 0 < e ∧
          (((f : Ω) ∈ C.R ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u)‖ = 1) ∨
           (∃ i, (f : Ω) = C.x i ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x i‖ = 1) ∨
           ((f : Ω) = C.x0 ∧ ‖u (ℓ l) ^ e * (PowerSeries.coeff e (τ' f) : adjoinRange (adjoinRange K₀ T) u) / C.x0‖ = 1)))

def ImagesExtensionPropertyOfAmbient : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω],
    IsAmbientField g Ω → Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.ChartDescent.HasMonomialLocalUniformizationOnSubfields g.Eb Ω (normValuation Ω) →
    ∀ K₀ : IntermediateField g.Eb Ω, Algebra.EssFiniteType g.Eb K₀ → ImagesHaveExtensionProperty K₀

end Desingularization.SemistableReduction.LevelSubrings
