import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.PrincipalLevelIdealsOnTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace PrincipalLevelIdeals

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def ExistsLogResolutionPrincipalizingLevelIdeals : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Vt : PointSpace k (T.Kf (i+1))) (Vc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂),
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) Vt → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc →
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube Vt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc → IsTorsorLogBlowupIdeal D Vc m →
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) r₀ →
  ∃ mm : IdealSheaf k D.K₂, IsCoherentIdeal (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm ∧
    D.X2.F.G.IsHomogeneousIdeal (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm ∧
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m, IsMonomialIdealAt (boundaryIdeal D) mm R) ∧
    (normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm).Nonempty ∧
    D.X2.F.G.IsCoveredByHomogeneousCharts (normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm) ∧
    (∀ R ∈ normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm, IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R ∧
      IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 6 16) R ∧ IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 10 16) R) ∧
    IsInvertibleMonomialIdeal D.X2.F (normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm) (psiNumerator D) ∧
    IsInvertibleMonomialIdeal D.X2.F (normalizedBlowup (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) mm) (psiDenominator D)

end
end PrincipalLevelIdeals
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
