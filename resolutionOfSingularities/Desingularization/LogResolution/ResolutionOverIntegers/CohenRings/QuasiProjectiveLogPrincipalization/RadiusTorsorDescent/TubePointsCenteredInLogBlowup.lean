import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace CenteredTubePoints

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def RestrictionMapsTorsorPointsToCubePoints : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀), ∀ w₂ ∈ D.X2.F.normSphere,
  restrictToSubfield (K := T.Kf (i+2)) w₂ ∈ (T.X' (i+2)).F.normSphere

def CubeTubePointsCentredInLogBlowup : Prop := ∀ (U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))),
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc →
  ∀ w ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) w ∈ (T.X' (i+1)).F.tube U → w ∈ (T.X' (i+2)).F.tube Uc

def TorsorTubePointsCentredInLogBlowup : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂),
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc → IsTorsorLogBlowupIdeal D Uc m →
  ∀ w₂ ∈ D.X2.F.normSphere, restrictToSubfield (K := T.Kf (i+2)) w₂ ∈ (T.X' (i+2)).F.tube Uc →
    ∃ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m, w₂.IsCentredAt R

end
end CenteredTubePoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
