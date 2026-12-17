import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.BlowupModelOfRadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.ExcellenceHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def NormalizedClosureCoveredByCharts : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ →
  ∀ (L M : Type u) [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field M] [Algebra Λ M] [FaithfulSMul Λ M]
    (V : PointSpace Λ L) (ξ : Subalgebra Λ L) (ρ : ξ →ₐ[Λ] M),
    IsNormalVariety V → ξ ∈ V → Function.Surjective ρ → (∀ x : ξ, ρ x = 0 ↔ ¬ IsUnitIn ξ (x : L)) →
    IsOpenSubspace (normalizedClosure V ξ ρ) (normalizedClosure V ξ ρ)

def IsOpenNormalizedClosureOfImage : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ →
  ∀ (L K' M : Type u) [Field L] [Algebra Λ L] [FaithfulSMul Λ L] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    [Field M] [Algebra Λ M] [FaithfulSMul Λ M] (V : PointSpace Λ L) (η ξ : Subalgebra Λ L) (h : ξ ≤ η)
    (ρ : η →ₐ[Λ] K') (ρX : imageInResidueField η ρ ξ →ₐ[Λ] M) (X' : PointSpace Λ K'),
    IsNormalVariety V → ξ ∈ V → η ∈ V → Function.Surjective ρ → (∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : L)) →
    Function.Surjective ρX → (∀ x : imageInResidueField η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField η ρ ξ) (x : K')) →
    X' ⊆ {R' | ∃ R ∈ V, R ≤ η ∧ R' = imageInResidueField η ρ R} →
    IsOpenSubspace (normalizedClosure X' (imageInResidueField η ρ ξ) ρX) (normalizedClosure V ξ (compositeResidueMap h ρ ρX))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
