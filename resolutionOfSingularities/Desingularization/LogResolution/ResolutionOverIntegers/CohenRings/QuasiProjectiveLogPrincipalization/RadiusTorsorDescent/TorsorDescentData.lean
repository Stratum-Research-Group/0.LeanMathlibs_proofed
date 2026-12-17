import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorFrame
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ} {r₀ : ℕ} (D : RadiusTorsorFrame T i r₀)

def IsTorsorLogBlowupIdeal (U : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂) : Prop :=
  IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m ∧ D.X2.F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m ∧
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt, IsMonomialIdealAt (boundaryIdeal D) m R) ∧
    ∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F U r₀ D.Tt) m, IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R

def IsPrincipalizingTorsorLogBlowup (s₁ : IdealSheaf k (T.Kf (i+1))) (Vt : PointSpace k (T.Kf (i+1))) (Vc : PointSpace k (T.Kf (i+2))) (Y : PointSpace k D.K₂)
    (sY : IdealSheaf k D.K₂) : Prop :=
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc ∧
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube Vt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc ∧
  (∃ m, IsTorsorLogBlowupIdeal D Vc m ∧ Y = normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m) ∧
  StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Y ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.WindowHypotheses (p := p) D.X2.F (IsEquivariant V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) r₀ ∧
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) sY ∧ IsOpenSubspace Y (normalizedBlowup D.X2.F.X sY) ∧
  (∀ R ∈ Y, IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 6 16) R ∧ IsPrincipalAt (levelIdeal (boundaryIdeal D) (cubeVariableIdeal D) unitIdeal 10 16) R ∧
    IsPrincipalAt (pullback D.X2.F.X (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s₁))) R) ∧
  IsInvertibleMonomialIdeal D.X2.F Y (psiNumerator D) ∧ IsInvertibleMonomialIdeal D.X2.F Y (psiDenominator D) ∧
  ∀ w ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) w ∈ (T.X' (i+1)).F.tube Vt →
    ∃ w₂ ∈ D.X2.F.tube Y ∩ D.X2.F.normSphere, w₂.RestrictsTo w

def IsJacobianCutData (Jc : IdealSheaf k (T.Kf (i+1))) (V' : PointSpace k (T.Kf (i+1))) (N₀ : Set (LocalSeminorm k (T.Kf (i+1)))) (Y : PointSpace k D.K₂)
    (V'' : PointSpace k (T.Kf (i+1))) (Vc2 : PointSpace k (T.Kf (i+2))) (Vs : PointSpace k D.K₂) (J₁ : IdealSheaf k D.K₂) : Prop :=
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V'' ∧
  (∃ m, IsCoherentIdeal V' m ∧ (∀ R ∈ V', IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) m R) ∧ IsOpenSubspace V'' (normalizedBlowup V' m)) ∧
  N₀ ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube V'' ∧
  (∀ P ∈ boundaryPoints (Vp := V) (t := tt) (T.X' (i+1)).F V'',
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P ^ (2 * r₀)) ∧
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc2 ∧
  IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube V'' (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc2 ∧
  (∃ m, IsTorsorLogBlowupIdeal D Vc2 m ∧ IsOpenSubspace Vs (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m)) ∧
  StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Vs ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver Vs Y ∧ D.X2.F.IsAdmissibleIdeal Y J₁ ∧ IsOpenSubspace Vs (normalizedBlowup Y J₁) ∧
  (∀ P ∈ levelUntiltPoints V tt D Y V'', ∃ R ∈ Vs, IsCenter P R) ∧
  ∀ w₂ ∈ D.X2.F.tube Y ∩ D.X2.F.normSphere,
    restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.tube V'' → w₂ ∈ D.X2.F.tube Vs

def LevelUntiltPointsClosedUnderMoves (Y : PointSpace k D.K₂) (V'' : PointSpace k (T.Kf (i+1))) (J₁ : IdealSheaf k D.K₂) : Prop :=
  ∀ P ∈ levelUntiltPoints V tt D Y V'', ∀ Q, IsMonomialRadiusMove D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) P Q →
    Q ∈ levelUntiltPoints V tt D Y V'' ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y J₁ Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y J₁ P

def IsLevelCoveringIdeal (Y Vs : PointSpace k D.K₂) (I₀ : IdealSheaf k D.K₂) : Prop :=
  IsMonomialRadiusStable D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) Y I₀ ∧ IsOpenSubspace (cubeVariableNormGeLocus D Y 6) (normalizedBlowup Y I₀) ∧
    IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.dominatingPart Vs (cubeVariableNormLeLocus D Y 10)) (normalizedBlowup Y I₀)

def IsMutuallyConstantResolvingIdeal (Y : PointSpace k D.K₂) (V'' : PointSpace k (T.Kf (i+1))) (I₀ I : IdealSheaf k D.K₂) : Prop :=
  IsMonomialRadiusStable D.X2.F (openMoves V tt D) Y (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.principalIdeal D.Tt) Y I ∧
  ∀ P ∈ levelUntiltPoints V tt D Y V'', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm D.X2.F.X D.X2.F.π P = Real.exp (-1) →
    (∃ R ∈ normalizedBlowup Y I, IsCenter P R) ∧ (∀ R ∈ normalizedBlowup Y I, IsCenter P R → IsStrictNormalCrossingsPrincipal (boundaryIdeal D) R) ∧
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiNumerator D) P ≤ Real.exp (-1) * Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm Y (psiDenominator D) P →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsConstOnUnitBall D.X2.F (normalizedBlowup Y I₀) Y I P ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsConstOnUnitBall D.X2.F (normalizedBlowup Y I) Y I₀ P)

def IsTorsorLiftData (s₁ : IdealSheaf k (T.Kf (i+1))) (N₀ : Set (LocalSeminorm k (T.Kf (i+1)))) (Vc Vc2 : PointSpace k (T.Kf (i+2)))
    (V2s Ay2 As2 : PointSpace k D.K₂) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain D.X2.F (IsEquivariant V tt D) V2s ∧ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsUnitRadiusQuotient (T.X' (i+2)).F D.Tt r₀ V2s ∧
  (∀ R ∈ V2s, IsPrincipalAt (pullToExtension (T.X' (i+2)).F.X (pullToExtension (T.X' (i+1)).F.X s₁)) R) ∧
  IsOpenSubspace Ay2 V2s ∧ D.X2.F.G.IsCoveredByHomogeneousCharts Ay2 ∧
  (∃ m, IsTorsorLogBlowupIdeal D Vc m ∧ IsOpenSubspace Ay2 (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc r₀ D.Tt) m)) ∧
  IsOpenSubspace As2 V2s ∧ D.X2.F.G.IsCoveredByHomogeneousCharts As2 ∧
  (∃ m, IsTorsorLogBlowupIdeal D Vc2 m ∧ IsOpenSubspace As2 (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m)) ∧
  ∀ u ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) u ∈ N₀ → ∃ w₂ ∈ D.X2.F.normSphere, w₂.RestrictsTo u ∧
    (∃ R ∈ V2s, w₂.IsCentredAt R) ∧
    (-1/8 < Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) → ∃ R ∈ Ay2, w₂.IsCentredAt R) ∧
    (Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) < -7/8 → ∃ R ∈ As2, w₂.IsCentredAt R)

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ}

def IsDescentData (s₁ : IdealSheaf k (T.Kf (i+1))) (N₀ : Set (LocalSeminorm k (T.Kf (i+1)))) (Vc Vc2 : PointSpace k (T.Kf (i+2)))
    (XX : IdealSheaf k (T.Kf (i+2))) (Ay As : PointSpace k (T.Kf (i+2))) : Prop :=
  IsStableOnCube V tt B T (i+2) XX ∧ IsOpenSubspace Ay (normalizedBlowup (T.X' (i+2)).F.X XX) ∧ IsOpenSubspace As (normalizedBlowup (T.X' (i+2)).F.X XX) ∧
  (∃ m, IsCoherentIdeal Vc m ∧ (∀ R ∈ Vc, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) m R) ∧ IsOpenSubspace Ay (normalizedBlowup Vc m)) ∧
  (∃ m, IsCoherentIdeal Vc2 m ∧ (∀ R ∈ Vc2, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) m R) ∧ IsOpenSubspace As (normalizedBlowup Vc2 m)) ∧
  ∀ u ∈ (T.X' (i+2)).F.normSphere, restrictToSubfield (K := T.Kf (i+1)) u ∈ N₀ →
    IsSeenMonomiallyAt (T.X' (i+2)).F XX (pullToExtension (T.X' (i+1)).F.X s₁) u ∧
    (-1/8 < Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) → ∃ R ∈ Ay, u.IsCentredAt R) ∧
    (Real.log (idealNorm (T.X' (i+2)).F.X (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.cubeVariableIdeal T (i+1)) u) < -7/8 → ∃ R ∈ As, u.IsCentredAt R)

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
