import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.EqualizingLogBlowupConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GlobalStabilization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace LevelSetInvariance

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def IsUnitRadiusQuotientAndPrincipalOfLiesOverLocal : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) s₁ Vt Vc (Y : PointSpace k D.K₂) sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
  ∀ W : PointSpace k D.K₂, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W Y → (∀ R ∈ W, IsLocalSubalgebra R) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsUnitRadiusQuotient (T.X' (i+2)).F D.Tt r₀ W ∧
    ∀ R ∈ W, IsPrincipalAt (pullToExtension (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s₁)) R

def ExistsMonomialExtensionOnRadiusTorsorOfPos : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (U : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (A : PointSpace k D.K₂)
    (mm : IdealSheaf k D.K₂), 0 < r₀ →
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) U → IsTorsorLogBlowupIdeal D U m → IsOpenSubspace A (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m) →
  A.Nonempty → D.X2.F.G.IsCoveredByHomogeneousCharts A → IsCoherentIdeal A mm → D.X2.F.G.IsHomogeneousIdeal A mm → (∀ R ∈ A, IsMonomialIdealAt (boundaryIdeal D) mm R) →
  (∀ R ∈ normalizedBlowup A mm, IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R) →
  ∃ m', IsTorsorLogBlowupIdeal D U m' ∧ IsOpenSubspace (normalizedBlowup A mm) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m')

end
end LevelSetInvariance
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
