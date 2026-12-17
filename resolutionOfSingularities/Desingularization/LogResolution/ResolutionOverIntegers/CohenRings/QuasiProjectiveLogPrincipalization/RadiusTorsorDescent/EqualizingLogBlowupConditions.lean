import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GlobalStabilization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace LevelSetInvariance

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} {r₀ : ℕ}

def regularSncLocus (D : RadiusTorsorFrame T i r₀) (Y : PointSpace k D.K₂) (I : IdealSheaf k D.K₂) : PointSpace k D.K₂ :=
  {R | R ∈ normalizedBlowup Y I ∧ IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R}

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def ExistsAdmissibleIdealsMutuallyDominated : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Y : PointSpace k D.K₂) (sY I I₀ : IdealSheaf k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Y → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) sY → IsOpenSubspace Y (normalizedBlowup D.X2.F.X sY) →
    IsMonomialRadiusStable D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) Y I → IsMonomialRadiusStable D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) Y I₀ →
    ∃ I₂' I₀' : IdealSheaf k D.K₂, D.X2.F.IsAdmissibleIdeal D.X2.F.X I₂' ∧ D.X2.F.IsAdmissibleIdeal D.X2.F.X I₀' ∧
      IsOpenSubspace (regularSncLocus D Y I) (normalizedBlowup D.X2.F.X I₂') ∧ IsOpenSubspace (normalizedBlowup Y I₀) (normalizedBlowup D.X2.F.X I₀') ∧
      ∀ w ∈ D.X2.F.normSphere, ∀ P : UntiltPoint V k D.K₂ tt, P.LiesOver w → P ∈ boundaryPoints D.X2.F Y →
        (∃ R ∈ regularSncLocus D Y I, w.IsCentredAt R) → (∃ R ∈ normalizedBlowup Y I₀, IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R ∧ w.IsCentredAt R) →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsConstOnUnitBall D.X2.F (normalizedBlowup Y I₀) Y I P → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsConstOnUnitBall D.X2.F (normalizedBlowup Y I) Y I₀ P →
        IsDominatedByMonomials D.X2.F I₂' I₀' w ∧ IsDominatedByMonomials D.X2.F I₀' I₂' w

def SncLocusAndLevelSetsInvariant : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Y Vs : PointSpace k D.K₂) (I : IdealSheaf k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Y → IsMonomialRadiusStable D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) Y I →
    (∀ R ∈ Y, IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 6 16) R ∧ IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 10 16) R) →
    StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Vs → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver Vs Y →
    D.X2.F.G.IsCoveredByHomogeneousCharts (regularSncLocus D Y I) ∧ IsEquivariant V tt D (regularSncLocus D Y I) ∧
    D.X2.F.G.IsCoveredByHomogeneousCharts (cubeVariableNormGeLocus D Y 6) ∧ D.X2.F.G.IsCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart Vs (cubeVariableNormLeLocus D Y 10))

def LogBlowupOfOpenExtendsToRadiusTorsor : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (U : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) (A : PointSpace k D.K₂)
    (mm : IdealSheaf k D.K₂),
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) U → IsTorsorLogBlowupIdeal D U m → IsOpenSubspace A (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m) →
  A.Nonempty → D.X2.F.G.IsCoveredByHomogeneousCharts A → IsCoherentIdeal A mm → D.X2.F.G.IsHomogeneousIdeal A mm → (∀ R ∈ A, IsMonomialIdealAt (boundaryIdeal D) mm R) →
  (∀ R ∈ normalizedBlowup A mm, IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R) →
  ∃ m', IsTorsorLogBlowupIdeal D U m' ∧ IsOpenSubspace (normalizedBlowup A mm) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m')

def LiftAndLevelAtCubePoint : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ V'' Vc2 Vs J₁, IsJacobianCutData V tt D Jc V' N₀ Y V'' Vc2 Vs J₁ →
    ∀ u ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) u ∈ N₀ → ∃ (w₂ : LocalSeminorm k D.K₂) (P : UntiltPoint V k D.K₂ tt),
      w₂ ∈ D.X2.F.normSphere ∧ w₂.RestrictsTo u ∧ w₂ ∈ D.X2.F.tube Y ∧ w₂ ∈ D.X2.F.tube Vs ∧ P.LiesOver w₂ ∧ P ∈ levelUntiltPoints V tt D Y V'' ∧
      (-1/8 < Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiNumerator D) P ≤ Real.exp (-1) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiDenominator D) P ∧ ∀ R ∈ Y, w₂.IsCentredAt R → R ∈ cubeVariableNormGeLocus D Y 6) ∧
      (Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) < -7/8 →
        Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiNumerator D) P ≤ Real.exp (-1) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiDenominator D) P ∧ ∀ R ∈ Y, w₂.IsCentredAt R → R ∈ cubeVariableNormLeLocus D Y 10)

end
end LevelSetInvariance
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
