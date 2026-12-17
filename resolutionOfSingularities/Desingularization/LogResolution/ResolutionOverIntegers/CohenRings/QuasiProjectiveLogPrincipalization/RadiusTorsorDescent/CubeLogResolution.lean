import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.BoundaryRegularOpenConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsDominatedByMonomials)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsSeenMonomiallyAt restrictToSubfield)
universe u

namespace CenteredTubePoints
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (blowupLogRegularLocus)
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.BoundaryRegularOpen (dominatingPrincipalLocus)

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def IsJacobianBoundedDomain (r₀ : ℕ) (Jc : IdealSheaf k (T.Kf (i+1))) (V' : PointSpace k (T.Kf (i+1))) (N₀ : Set (LocalSeminorm k (T.Kf (i+1))))
    (V'' : PointSpace k (T.Kf (i+1))) : Prop :=
  StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V'' ∧
  (∃ m, IsCoherentIdeal V' m ∧ (∀ R ∈ V', IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) m R) ∧ IsOpenSubspace V'' (normalizedBlowup V' m)) ∧
  N₀ ∩ (T.X' (i+1)).F.normSphere ⊆ (T.X' (i+1)).F.tube V'' ∧
  (∀ P ∈ boundaryPoints (Vp := V) (t := tt) (T.X' (i+1)).F V'',
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (T.X' (i+1)).F.X (T.X' (i+1)).F.π P ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V' Jc P ^ (2 * r₀))

def ExistsJacobianBoundedDomain : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ →
  ∃ V'', IsJacobianBoundedDomain V tt T i r₀ Jc V' N₀ V''

def ExistsLogResolutionOfCube : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ U : PointSpace k (T.Kf (i+1)), StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) U →
  ∃ Vc2, StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc2 ∧
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube U (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc2

def CubeQuasiProjectiveAndBoundaryPrincipal (p : ℕ) [Fact p.Prime] : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀),
  Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections (T.X' (i+2)).F) ∧ (∀ R ∈ (T.X' (i+2)).F.X, IsPrincipalAt (T.X' (i+2)).F.π R) ∧
    (RadiusExponentDominatesDimAddPDegree p (T.X' (i+1)).F 2 r₀ → StablePrincipalization.RadiusExponentLargeEnough p D.X2.F r₀)

def NormSpherePointCentredInTorsorLogBlowup : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (V'' : PointSpace k (T.Kf (i+1))) (Vc2 : PointSpace k (T.Kf (i+2)))
    (m : IdealSheaf k D.K₂), StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+1)) V'' → StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc2 →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube V'' (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc2 → IsTorsorLogBlowupIdeal D Vc2 m →
    ∀ w₂ ∈ D.X2.F.normSphere, restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.tube V'' →
      restrictToSubfield (K := T.Kf (i+2)) w₂ ∈ (T.X' (i+2)).F.normSphere ∧
      restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.normSphere ∧
      ∃ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m, w₂.IsCentredAt R

def PrincipalPullbackOnTorsorLogBlowup : Prop := ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (s' m₁ : IdealSheaf k (T.Kf (i+1))) (V' V'' : PointSpace k (T.Kf (i+1)))
    (Vc2 : PointSpace k (T.Kf (i+2))) (m : IdealSheaf k D.K₂), IsStableOnCube V tt B T (i+1) s' → IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') →
    IsCoherentIdeal V' m₁ → IsOpenSubspace V'' (normalizedBlowup V' m₁) →
    IsLogBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F) (cube V'' (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) 1 (T.μ (i+1))) Vc2 → IsTorsorLogBlowupIdeal D Vc2 m →
    ∀ R ∈ normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m,
      IsPrincipalAt (pullback D.X2.F.X (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s'))) R

def PullFromCubeIsStableAdmissible : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (J : IdealSheaf k (T.Kf (i+2))), IsStableOnCube V tt B T (i+2) J →
  Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) (pullFromCube D J)

def PullToExtensionDominatedByStableIdeal : Prop := IsGoodPerfectValuation k p κ tt V B → BaseGermAxioms V tt B T →
  ∀ r₀ s₁ s' Jc Vt V' K₀ N₀, TorsorDescentHypotheses V tt T i r₀ s₁ s' Jc Vt V' K₀ N₀ → ∀ (D : RadiusTorsorFrame T i r₀) Vc Y sY, IsPrincipalizingTorsorLogBlowup V tt D s₁ Vt Vc Y sY →
    ∀ w₂ ∈ D.X2.F.tube Y ∩ D.X2.F.normSphere, restrictToSubfield (K := T.Kf (i+1)) (restrictToSubfield (K := T.Kf (i+2)) w₂) ∈ (T.X' (i+1)).F.tube Vt →
      IsDominatedByMonomials D.X2.F (pullFromCube D (pullToExtension (T.X' (i+1)).F.X s₁)) sY w₂

end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (κ : Type u) [Field κ] [CharP κ p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {mm : ℕ} (tt : Fin mm → k) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F) (i : ℕ)

def CutIsSncDomainOfTorsorLogBlowup : Prop := IsGoodPerfectValuation k p κ tt V B → ∀ (r₀ : ℕ) (D : RadiusTorsorFrame T i r₀) (Vc2 : PointSpace k (T.Kf (i+2))) (m sS s' m' sY : IdealSheaf k D.K₂)
    (Y : PointSpace k D.K₂),
    StablePrincipalization.IsChainDomain V tt (some B.N) (T.X' (i+2)) Vc2 → IsTorsorLogBlowupIdeal D Vc2 m →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsSncDomain D.X2.F (IsEquivariant V tt D) (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) sS → IsOpenSubspace (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) (normalizedBlowup D.X2.F.X sS) →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) s' → IsCoherentIdeal (blowupLogRegularLocus D.X2.F sS) m' → D.X2.F.G.IsHomogeneousIdeal (blowupLogRegularLocus D.X2.F sS) m' →
    (∀ R ∈ blowupLogRegularLocus D.X2.F sS, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) m' R) →
    IsOpenSubspace (normalizedBlowup (blowupLogRegularLocus D.X2.F sS) m') (normalizedBlowup D.X2.F.X s') →
    (∀ R ∈ normalizedBlowup (blowupLogRegularLocus D.X2.F sS) m', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F) R) →
    StablePrincipalization.IsChainDomain V tt (some B.N) D.X2 Y → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.IsStableAdmissibleIdeal D.X2.F (IsStable V tt D) sY → IsOpenSubspace Y (normalizedBlowup D.X2.F.X sY) →
    (dominatingPrincipalLocus D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) sS m' sY Y).Nonempty ∧
    D.X2.F.G.IsCoveredByHomogeneousCharts (dominatingPrincipalLocus D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) sS m' sY Y) ∧
    IsEquivariant V tt D (dominatingPrincipalLocus D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) sS m' sY Y) ∧
    (∃ m'', IsTorsorLogBlowupIdeal D Vc2 m'' ∧ IsOpenSubspace (dominatingPrincipalLocus D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) sS m' sY Y)
      (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m'')) ∧
    ∃ J₁, D.X2.F.IsAdmissibleIdeal Y J₁ ∧ IsOpenSubspace (dominatingPrincipalLocus D.X2.F (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.radiusTorsor (T.X' (i+2)).F Vc2 r₀ D.Tt) m) sS m' sY Y) (normalizedBlowup Y J₁)

end
end CenteredTubePoints
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution
