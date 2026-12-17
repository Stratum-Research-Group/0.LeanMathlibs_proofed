import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BaseChangedToricChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

universe u

variable (k : Type u) [CommRing k] {m : ℕ} (t : Fin m → k)

def LocalToricFormOfNormalizedBlowupChart : Prop :=
  ∀ (K' : Type u) [Field K'] [Algebra k K'] [FaithfulSMul k K'] (p : ℕ) (π₁ π' : IdealSheaf k K') (B₀ R₁ : Subalgebra k K') (G m₁ : Set K')
    (j : K') (R' : Subalgebra k K'), p.Prime → ¬ IsUnit (p : k) → (p : K') ∈ π₁ R₁ → (∀ i, algebraMap k K' (t i) ∈ π₁ R₁) →
    (∃ g, π₁ R₁ = spanIn R₁ {g}) →
    IsChartPoint R₁ → IsLogRegular π₁ R₁ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π₁ R₁ → m₁ = spanIn R₁ (m₁ ∩ boundaryMonoid π₁ R₁) → j ∈ m₁ → j ≠ 0 →
    R' ∈ spec (normalization (Algebra.adjoin k ((R₁ : Set K') ∪ (fun f => f / j) '' m₁))) → Dominates R' R₁ →
    π' R' = spanIn R' (π₁ R₁) → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm B₀ G π' R'

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
