import Mathlib

universe u

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation

def ExistsSeparablePrimitiveElement : Prop :=
  ∀ (Ω : Type u) [Field Ω] (κ' : Subfield Ω) {m : ℕ} (t₀ : Fin m → Ω) {ι : Type} [Fintype ι] (h : ι → Ω),
    (∀ i, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) (h i) ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) (h i)) →
    ∃ y : Ω, IsIntegral (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      IsSeparable (IntermediateField.adjoin κ' (Set.range t₀)) y ∧
      (IntermediateField.adjoin κ' (insert y (Set.range t₀)) : Set Ω) =
        (IntermediateField.adjoin κ' (Set.range t₀ ∪ Set.range h) : Set Ω)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableApproximation
