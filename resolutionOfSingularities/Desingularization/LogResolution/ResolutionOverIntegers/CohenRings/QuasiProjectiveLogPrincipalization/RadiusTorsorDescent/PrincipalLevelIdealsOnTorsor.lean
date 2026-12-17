import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CubeLogResolution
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

def NormSpherePointInTubeOfCubeLogBlowup : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ (s₁ : IdealSheaf k (T.Kf (i+1))) (Vt : PointSpace k (T.Kf (i+1))) (Vc : PointSpace k (T.Kf (i+2))),
  IsStableOnCube V tt B T (i+1) s₁ → IsOpenSubspace Vt (normalizedBlowup (T.X' (i+1)).F.X s₁) → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) Vt →
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc →
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube Vt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc →
  ∀ w ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) w ∈ (T.X' (i+1)).F.tube Vt → w ∈ (T.X' (i+2)).F.tube Vc

def ExistsTorsorLogBlowupWithPrincipalLevelIdeals : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (s₁ : IdealSheaf k (T.Kf (i+1)))
    (Vt : PointSpace k (T.Kf (i+1))) (Vc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂),
  IsStableOnCube V tt B T (i+1) s₁ → IsOpenSubspace Vt (normalizedBlowup (T.X' (i+1)).F.X s₁) → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) Vt →
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc →
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube Vt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc → IsTorsorLogBlowupIdeal D Vc m →
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) →
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) r₀ →
  ∃ m' : IdealSheaf k D.K₂, IsTorsorLogBlowupIdeal D Vc m' ∧
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m') ∧
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m') (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) r₀ ∧
    (∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m',
      IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 6 16) R ∧ IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 10 16) R ∧
      IsPrincipalAt (pullback D.X2.F.X (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s₁))) R) ∧
    IsInvertibleMonomialIdeal D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m') (psiNumerator D) ∧
    IsInvertibleMonomialIdeal D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m') (psiDenominator D) ∧
    ∀ w₂ ∈ D.X2.F.tube (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) ∩ D.X2.F.normSphere,
      w₂ ∈ D.X2.F.tube (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m')

end
end PrincipalLevelIdeals
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
