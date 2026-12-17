import Desingularization.LogResolution.FFiniteResolution.GroundChange.AnchorFlowBounds
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

variable (k : Type u) [Field k] (p : ℕ) [Fact p.Prime]

def NormCoeffFlowAtAnchorLtOne : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y, (∃ i, (Y.T.an.s0 i : K) = Desingularization.LogResolution.ArtinSchreierFlows.lastCoord t hj) →
    ∀ b (m : ℕ), 0 < m → ‖PowerSeries.coeff m (W.ψ (Y.T.an.al (Y.T.an.ss b)))‖ < 1

def ExistsIsometricTaylorShift : Prop := Desingularization.LogResolution.ArtinSchreierFlows.ForallFlatLevel k p fun {K P _ _ _ _ _ η n t j hj} _ Y =>
  ∀ (W : Desingularization.LogResolution.ArtinSchreierFlows.LineFlow Y) (Z : Desingularization.LogResolution.ArtinSchreierFlows.FlowStartData W) (Om : Type u) [NormedField Om] [IsUltrametricDist Om]
    [CompleteSpace Om] (ξ : Z.E.Q →+* Om), (∀ x, ‖ξ x‖ = ‖x‖) →
    ∃ xd : {δ : Om // ‖δ‖ < 1} → (Z.Kb →+* Om),
      (∀ (δ : {δ : Om // ‖δ‖ < 1}) x, ‖xd δ x‖ = ‖(x : Z.E.Q)‖) ∧
      (∀ (δ : {δ : Om // ‖δ‖ < 1}) x, ‖xd δ x - ξ x‖ ≤ ‖(δ : Om)‖ * ‖(x : Z.E.Q)‖) ∧
      (∀ (δ : {δ : Om // ‖δ‖ < 1}) (x : Z.Kb) (g : Y.T.K'), (x : Z.E.Q) = Z.κ g → xd δ x = ξ x) ∧
      (∀ (δ : {δ : Om // ‖δ‖ < 1}) (x : Z.Kb), (x : Z.E.Q) = Z.b₀ → xd δ x = ξ x + δ) ∧
      ∀ (δ : {δ : Om // ‖δ‖ < 1}) (g : Y.T.K') (x : Z.Kb), (x : Z.E.Q) = Z.E.i g →
        HasSum (fun m : ℕ => ξ (Z.E.i ((PowerSeries.coeff m (W.ψ g) : Y.T.K') : P)) * (δ : Om) ^ m) (xd δ x)

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
