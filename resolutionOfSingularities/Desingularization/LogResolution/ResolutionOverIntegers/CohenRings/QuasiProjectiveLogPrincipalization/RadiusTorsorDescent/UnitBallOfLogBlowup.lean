import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace UnitBallLifting

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def RestrictionCentredInCubeDomain : Prop := MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc → IsTorsorLogBlowupIdeal D Uc m →
    IsOpenSubspace W (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) →
    ∀ (P : UntiltPoint V k D.K₂ tt) (P' : UntiltPoint V k (T.Kf (i+2)) tt),
      OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂) P P' → P ∈ boundaryPoints (Vp := V) (t := tt) D.X2.F W →
      P' ∈ boundaryPoints (Vp := V) (t := tt) (T.X' (i+2)).F Uc

def InUnitBallOfCubeLogBlowup : Prop := MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (U : PointSpace k (T.Kf (i+1))) (Uc : PointSpace k (T.Kf (i+2))),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Uc →
    ∀ (P Q : UntiltPoint V k (T.Kf (i+2)) tt) (P₁ Q₁ : UntiltPoint V k (T.Kf (i+1)) tt),
      OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))) P P₁ →
      OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))) Q Q₁ →
      P ∈ boundaryPoints (Vp := V) (t := tt) (T.X' (i+2)).F Uc → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) U P₁ Q₁ →
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P (T.μ (i+1)) b ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q (T.μ (i+1)) b) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) Uc P Q

def InUnitBallOfTorsorLogBlowup : Prop := MonicPolynomialsHaveRoots V → UntiltFieldIsValued V →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Uc : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (W : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Uc → IsTorsorLogBlowupIdeal D Uc m →
    IsOpenSubspace W (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Uc r₀ D.Tt) m) → StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 W →
    ∀ (P Q : UntiltPoint V k D.K₂ tt) (P' Q' : UntiltPoint V k (T.Kf (i+2)) tt),
      OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂) P P' →
      OrderReductionOnBalls.UntiltRestrictsTo (IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂) Q Q' →
      P ∈ boundaryPoints (Vp := V) (t := tt) D.X2.F W → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) Uc P' Q' →
      (∃ b : O, b ≠ 0 ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller P D.Tt b ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsCloseToTeichmuller Q D.Tt b) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.InUnitBall (boundaryIdeal D) W P Q

end
end UnitBallLifting
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
