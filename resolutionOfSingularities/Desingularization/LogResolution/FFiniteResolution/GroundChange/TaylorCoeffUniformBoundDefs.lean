import Desingularization.LogResolution.FFiniteResolution.GroundChange.GenericAnchor
open scoped NNReal TensorProduct
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ThickLocalUniformization

def TaylorCoeffUniformBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (V : VisibilityData.{u} p), CharP V.Kb p → ∀ (K1P : Subfield V.KbP) (ρ'' : ℝ),
    V.HasFiniteFixingExtension K1P ρ'' →
    ∀ E₀ : Subring V.Kb, (∀ x ∈ V.Pf, x ∈ E₀) → (∀ x ∈ E₀, x ∈ V.E) →
    (∀ x ∈ V.E, ∀ ε : ℝ, 0 < ε → ∃ a ∈ E₀, ∃ b ∈ E₀, b ≠ 0 ∧ ‖x - a / b‖ < ε) →
    ∀ (i₀ : Fin V.e0) (Om : Type u) [NormedField Om] [IsUltrametricDist Om] [CompleteSpace Om] [IsAlgClosed Om]
      (ξ : V.Kb →+* Om), (∀ x, ‖ξ x‖ = ‖x‖) →
      Cardinal.mk (Set.range ξ) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) → Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Om) →
      (∀ r : ℝ, 0 ≤ r → ∃ x : Om, ‖x‖ = r) →
    ∀ lam : Om, ‖lam‖ < 1 →
    ∀ xd : {de : Om // ‖de‖ < 1} → (V.Kb →+* Om),
      (∀ de x, ‖xd de x‖ = ‖x‖) → (∀ de x, ‖xd de x - ξ x‖ ≤ ‖(de : Om)‖ * ‖x‖) →
      (∀ a ∈ E₀, ∃ A : Polynomial Om, ∀ de, xd de a = A.eval (de : Om)) →
      (∀ de i, i ≠ i₀ → xd de (V.al (V.s0 i)) = ξ (V.al (V.s0 i))) →
      (∀ de, xd de (V.al (V.s0 i₀)) = ξ (V.al (V.s0 i₀)) + lam * (de : Om)) →
    ∀ c : Fin V.e'' → ℕ → Om, (∀ b m, ‖c b m‖ < 1) →
      (∀ de b, xd de (V.al (V.ss b)) = ξ (V.al (V.ss b)) + ∑' m : ℕ, c b (m + 1) * (de : Om) ^ (m + 1)) →
    ∀ b, ∃ r : ℝ, r < 1 ∧ ∀ m : ℕ, 0 < m → ‖c b m‖ ≤ r

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
