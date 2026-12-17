import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace CubeBlowupInModel

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def CubeBlowupInModelBlowup : Prop :=
  ∀ (s : IdealSheaf k (T.Kf (i+1))) (U₀ U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))),
    IsStableOnCube V tt B T (i+1) s → IsOpenSubspace U₀ (normalizedBlowup (T.X' (i+1)).F.X s) → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U₀ →
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U →
    (U = U₀ ∨ ∃ m, IsCoherentIdeal U₀ m ∧ (∀ R ∈ U₀, IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) m R) ∧ IsOpenSubspace U (normalizedBlowup U₀ m)) →
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc →
    ∃ (V₀ : PointSpace k (T.Kf (i+2))) (J₀ : IdealSheaf k (T.Kf (i+2))),
      IsOpenSubspace V₀ (normalizedBlowup (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s)) ∧
      (∀ R ∈ V₀, IsLogRegular (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) R) ∧ IsCoherentIdeal V₀ J₀ ∧
      (∀ R ∈ V₀, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) J₀ R) ∧ Uc ⊆ normalizedBlowup V₀ J₀

end
end CubeBlowupInModel
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
