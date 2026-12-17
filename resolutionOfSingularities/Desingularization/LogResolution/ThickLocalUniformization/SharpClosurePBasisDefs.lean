import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

def MapMemSharpClosureOfPBasis : Prop :=
  ∀ (p e : ℕ) [Fact p.Prime] (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ L : Subfield Ω)
    [CharP κ p] (_t₀ : TaylorDatum κ p e) (K : Type u) [Field K] [Algebra κ K] [Algebra.EssFiniteType κ K], κ ≤ L →
    (∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) → IsFFinite κ p → ∀ (D : ℕ) (t : Fin D → K), IsPBasis p t →
    ∀ (g : K →+* Ω) (ρ : ℝ), ρ < 1 → (∀ c : κ, ‖g (algebraMap κ K c) - c‖ ≤ ρ) → (∀ x, g x ∈ closure (L : Set Ω)) →
    (∀ i, g (t i) ∈ sharpClosure κ L) → ∀ x, g x ∈ sharpClosure κ L

end Desingularization.LogResolution.ThickLocalUniformization
