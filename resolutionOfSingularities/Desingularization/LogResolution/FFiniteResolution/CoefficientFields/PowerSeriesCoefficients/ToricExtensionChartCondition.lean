import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.ChainToZeroPotential
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

def ExistsToricExtensionChart : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (κ : Subfield Ω) (l L : IntermediateField κ Ω)
    (C₁ : CoordinateChart p w κ l) (xn : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → Ω),
    IsTriviallyValued w κ → l ≤ L → L = l ⊔ IntermediateField.adjoin κ (Set.range xn) → (∀ k, IsAlgebraic l (xn k)) →
    Desingularization.MultiplicativelyIndependentValues w xn → (∀ k, w (xn k) < 1) →
    (∀ i, ∃ (u : Ω) (A : Fin (Desingularization.rationalRank (Desingularization.restrict w l)) → ℕ), u ∈ C₁.ambientSubring ∧ w u = 1 ∧
      C₁.boundary p w i = u * ∏ k, xn k ^ A k) →
    ∀ (hr : Desingularization.rationalRank (Desingularization.restrict w L) = Desingularization.rationalRank (Desingularization.restrict w l)), Desingularization.residueTrdeg κ (Desingularization.restrict w L) = Desingularization.residueTrdeg κ (Desingularization.restrict w l) →
    ∃ C : CoordinateChart p w κ L, (C₁.ambientSubring : Set Ω) ⊆ C.ambientSubring ∧ (∀ k, C.boundary p w k = xn (Fin.cast hr k)) ∧
      (∀ e ∈ C.ambientSubring, w e = 1 → e⁻¹ ∈ C.ambientSubring) ∧
      (∀ f ∈ C.ambientSubring, ∃ g ∈ Subring.closure ((C₁.ambientSubring : Set Ω) ∪ Set.range xn),
        ∃ h ∈ Subring.closure ((C₁.ambientSubring : Set Ω) ∪ Set.range xn), w h = 1 ∧ f = g / h)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
