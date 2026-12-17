import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization

def DimAddPDegreeEqOfDominates (p : ℕ) [Fact p.Prime] {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) : Prop :=
  ∀ V W : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V → ∀ R ∈ V, ∀ R' ∈ W, Dominates R' R →
    (1 : K) ∉ pullback F.X F.π R' → ∀ a b : ℕ, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R a → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R' b → a = b

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
