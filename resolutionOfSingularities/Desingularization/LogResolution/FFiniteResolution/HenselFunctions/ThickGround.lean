import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

open Desingularization.LogResolution.LocalMonomialization

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def HasFFiniteGround (K₀ : IntermediateField k Ω) : Prop :=
  ∃ (κ : Subfield Ω) (S : Finset Ω), (∀ c ∈ κ, c ≠ 0 → w c = 1) ∧ (∀ c ∈ κ, c ∈ K₀) ∧ (↑S : Set Ω) ⊆ K₀ ∧
    (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
    (K₀ : Set Ω) ⊆ Subfield.closure ((κ : Set Ω) ∪ ↑S)

def IsThick (K : IntermediateField k Ω) : Prop := Desingularization.LogResolution.ThickLocalUniformization.IsThick (ringExpChar Ω) (Desingularization.restrict w K)

def movedGround (κ : Subfield Ω) {K : IntermediateField k Ω} (Q : K →ₐ[k] Ω) : Subfield Ω :=
  (κ.comap (K.val : K →+* Ω)).map (Q : K →+* Ω)

def IsGround (κ : Subfield Ω) (K : IntermediateField k Ω) : Prop :=
  (∀ c ∈ κ, c ∈ K) ∧ (∀ c ∈ κ, c ≠ 0 → w c = 1) ∧
    (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
    ∃ S : Finset Ω, (K : Set Ω) ⊆ Subfield.closure ((κ : Set Ω) ∪ ↑S)

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
