import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.RefinedChartData
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.BoundaryPSpanning
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialPairs
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ToricModification
open scoped NNReal IntermediateField
open Polynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsRegularChartAtZeroPotential : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (N : ℕ) (τ : Fin N → Ω), σ.potential = 0 → IsBoundaryPSpanning p w σ τ →
      ∃ (d0 : RegularLocalChartData p w κ₀ τ) (β : Ω),
        IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) ψ ∧ RefinesStateBoundary d0 σ.toUniformizationState ∧
        (∀ g : Ω, IsMonomialInChart p w σ.ch g → IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) g) ∧
        IsMonomialFactorOfU d0 σ.toUniformizationState β ∧ CoordsIsPBasisOfClosure p w K d0 ∧ HasRankAndResidueCoords p w K d0 ∧
        (∀ (A : Subring Ω) (d : RegularLocalChartData p w κ₀ τ), adicCompletion w d0.R.toSubring ⊆ adicCompletion w d.R.toSubring →
          (∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((d0.x i : d0.R) : Ω)) →
          StateLiesIn (monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState →
          ∀ f ∈ d0.R, f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) ∧
        ∀ k, IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) ((σ.ch.y k : σ.ch.S) : Ω)

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

def IsBoundaryPSpanningRegularChart {κ : Subfield Ω} {N : ℕ} {τ : Fin N → Ω} (d : RegularLocalChartData p w κ τ) : Prop :=
  ∀ f ∈ adicCompletion w d.R.toSubring, ∃ (K : ℕ) (a : (Fin N → Fin p) → Ω), (∀ I, a I ∈ adicCompletion w d.R.toSubring) ∧
    (∏ i, ((d.x i : d.R) : Ω)) ^ (p * K) * f = ∑ I, (∏ i, τ i ^ (I i : ℕ)) * a I ^ p

end

def ExistsBoundaryPSpanningChartAtZeroPotential : Prop :=
  ForallStateContext.{u} p fun Ω _ _ w κ₀ K₀ n r₀ d₀ ψ => ∀ (K : IntermediateField κ₀ Ω), (K : Set Ω) = K₀ →
    ∀ (σ : ThickUniformizationState p w κ₀ K₀ (n + 1) r₀ d₀ ψ) (N : ℕ) (τ : Fin N → Ω), σ.potential = 0 → IsBoundaryPSpanning p w σ τ →
      ∃ (d0 : RegularLocalChartData p w κ₀ τ) (β : Ω),
        IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) ψ ∧ RefinesStateBoundary d0 σ.toUniformizationState ∧
        (∀ g : Ω, IsMonomialInChart p w σ.ch g → IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) g) ∧
        IsMonomialFactorOfU d0 σ.toUniformizationState β ∧ CoordsIsPBasisOfClosure p w K d0 ∧ HasRankAndResidueCoords p w K d0 ∧
        (∀ (A : Subring Ω) (d : RegularLocalChartData p w κ₀ τ), adicCompletion w d0.R.toSubring ⊆ adicCompletion w d.R.toSubring →
          (∀ i, IsMonomialInCompletion w d.R.toSubring (fun i => ((d.x i : d.R) : Ω)) ((d0.x i : d0.R) : Ω)) →
          StateLiesIn (monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) σ.toUniformizationState →
          ∀ f ∈ d0.R, f ∈ monomialFractionClosure w (A : Set Ω) d.R.toSubring (fun i => ((d.x i : d.R) : Ω))) ∧
        (∀ k, IsMonomialInCompletion w d0.R.toSubring (fun i => ((d0.x i : d0.R) : Ω)) ((σ.ch.y k : σ.ch.S) : Ω)) ∧
        (∀ f : d0.R, (f : Ω) ∈ closureSubfield w (K : Set Ω)) ∧ IsBoundaryPSpanningRegularChart p w d0

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
