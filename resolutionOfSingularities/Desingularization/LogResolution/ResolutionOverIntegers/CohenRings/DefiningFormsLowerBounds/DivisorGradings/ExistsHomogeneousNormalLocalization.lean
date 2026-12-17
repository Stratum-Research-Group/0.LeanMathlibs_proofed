import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DivisorConstruction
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

def ExistsHomogeneousNormalLocalization : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasOpenRegularLocusOfFiniteType Λ → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D) (A : Subalgebra Λ D.Hp.K),
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → D.Hp.F.G.IsHomogeneous A → Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace → A ≤ P.η → ∀ R' ∈ P.divisorSpace,
  R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (imageInResidueField P.η P.ρ A) →
  ∃ h ∈ imageInResidueField P.η P.ρ A, (∃ l, h ∈ P.gradingPiece l) ∧ IsUnitIn R' h ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (imageInResidueField P.η P.ρ A) h) ∧
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.away (imageInResidueField P.η P.ρ A) h) ⊆ P.divisorSpace

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound
