import Desingularization.LogResolution.ThickLocalUniformization.ChartBasic
import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def HasPDegree (K : IntermediateField k Ω) (n : ℕ) : Prop := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K n

end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def CoordinatesPSpanAndPDegree : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K),
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) (C.R : Set Ω) C.coordinates ∧ HasPDegree K (C.r + C.c + C.s)
def CoordinateIdealsPrime : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K) (J : Finset (Fin C.r ⊕ Fin C.c)),
  (∀ f ∈ C.R, ∀ g ∈ C.R, MemIdealSpan C.R (fun j : J => C.params j) (f * g) →
    MemIdealSpan C.R (fun j : J => C.params j) f ∨ MemIdealSpan C.R (fun j : J => C.params j) g) ∧
  ∀ i ∉ J, ¬ MemIdealSpan C.R (fun j : J => C.params j) (C.params i)
def ChartRingIsIntegrallyClosed : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R
def ChartRingIsRegularLocal : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K), ∃ _ : IsRegularLocalRing C.R,
  ringKrullDim C.R = (C.r + C.c : ℕ) ∧ ∀ f : C.R, f ∈ IsLocalRing.maximalIdeal C.R ↔ w f < 1

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
