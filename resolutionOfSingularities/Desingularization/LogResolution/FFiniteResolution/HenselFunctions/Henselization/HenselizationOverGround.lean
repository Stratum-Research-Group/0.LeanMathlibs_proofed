import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ThickGround
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [Algebra k Ω]

def henselizationOver (κ : Subfield Ω) (_w : Valuation Ω ℝ≥0) (F : IntermediateField k Ω) : Set Ω :=
  HenselianFunctions.sharpClosure (κ ⊓ F.toSubfield) F.toSubfield

def centerSubring (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) : Subring Ω := Subring.closure (Desingularization.LogResolution.LocalMonomialization.centerLocalization w B)

def normLtOneIdeal (R : Subring Ω) : Ideal R := Ideal.span {r | ‖(r : Ω)‖ < 1}

noncomputable def localHenselizationOver (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) : Set Ω := by
  classical
  exact if h : κ.toSubring ≤ centerSubring w B then
    letI : Algebra κ (centerSubring w B) := (Subring.inclusion h).toAlgebra
    {x | ∃ (f : (centerSubring w B →+* Ω) → Ω) (a₀ : centerSubring w B),
      HenselianFunctions.IsPresentedFunctionWithResidue κ (normLtOneIdeal (centerSubring w B)) f a₀ ∧ x = f (centerSubring w B).subtype}
  else ∅

def IsStableUnderAlgEquiv [IsUltrametricDist Ω] (κ : Subfield Ω) {K : IntermediateField k Ω} (C : Desingularization.LogResolution.LocalMonomialization.ValuationChart NormedField.valuation K)
    {N : ℕ} (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω) : Prop :=
  g '' localHenselizationOver κ NormedField.valuation (C.R ⊔ Algebra.adjoin k (Set.range a)) =
      localHenselizationOver κ NormedField.valuation (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
    ∀ i, g (C.x i) / C.x i ∈ localHenselizationOver κ NormedField.valuation (C.R ⊔ Algebra.adjoin k (Set.range a))

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
