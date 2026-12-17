import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RationalPowerIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.LogPrincipalizationDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (projectiveChart projectiveClosure IsQuasiProjective LogPrincipalization LogPrincipalizationNearBoundary HasStructureNearEveryPoint IdealsCosupportedInBoundary)

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def QuasiProjectiveLogPrincipalization : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X →
    ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealsCosupportedInBoundary F.toEquivariantBoundaryVariety I → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogPrincipalization F.toEquivariantBoundaryVariety I

def QuasiProjectiveHasStructureNearEveryPoint : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.HasStructureNearEveryPoint F.toEquivariantBoundaryVariety

def LogPrincipalizationNearBoundaryOfStructures : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (F : InvertibleBoundaryVariety Λ K 0 p t), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.HasStructureNearEveryPoint F.toEquivariantBoundaryVariety → ∀ (l : ℕ) (I : Fin l → IdealSheaf Λ K), Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealsCosupportedInBoundary F.toEquivariantBoundaryVariety I → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LogPrincipalizationNearBoundary F.toEquivariantBoundaryVariety I

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
