import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing
import Desingularization.LogResolution.ThickLocalUniformization.RepresentingSubringDefs
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω]

abbrev algebraOfLE {κ : Subfield Ω} {R : Subring Ω} (h : κ.toSubring ≤ R) : Algebra κ R := (Subring.inclusion h).toAlgebra

def henselValues (κ : Subfield Ω) (R : Subring Ω) : Set Ω :=
  {x | ∃ h : κ.toSubring ≤ R, letI := algebraOfLE h
    ∃ (f : (R →+* Ω) → Ω) (a₀ : R), IsPresentedFunctionWithResidue κ (normLtOneIdeal R) f a₀ ∧ x = f R.subtype}

structure IsValuationLocal (R : Subring Ω) : Prop where
  le : ∀ x ∈ R, ‖x‖ ≤ 1
  inv : ∀ x ∈ R, ‖x‖ = 1 → x⁻¹ ∈ R

def IsSmallTwistWithin {p e : ℕ} {κ : Subfield Ω} (t : TaylorDatum κ p e) (S : Set Ω) (χ : κ →+* Ω) : Prop :=
  ∃ σ : Fin e → Ω, (∀ b, σ b ∈ S ∧ ‖σ b‖ < 1) ∧ IsTwist t κ.subtype σ χ

def IsPoint (S : Subring Ω) (π : S →+* Ω) : Prop := ∀ f : S, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)

structure IsChartRing (κ : Subfield Ω) (R : Subring Ω) : Prop where
  hκ : κ.toSubring ≤ R
  loc : IsValuationLocal R
  noeth : IsNoetherianRing R
  eft : letI := algebraOfLE hκ; Algebra.EssFiniteType κ R
  inj : ∀ π', IsCompletionExtension (normLtOneIdeal R) R.subtype π' → Function.Injective π'

def completionImage (R : Subring Ω) : Set Ω := {x | ∃ π', IsCompletionExtension (normLtOneIdeal R) R.subtype π' ∧ x ∈ Set.range π'}

end Desingularization.LogResolution.ThickLocalUniformization
