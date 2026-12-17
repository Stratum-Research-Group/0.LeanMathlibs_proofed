import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.SncStableIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def IsOpenInBlowupOfStableIdeal (i : ℕ) : Prop :=
  ∀ (s' : IdealSheaf Λ (T.Kf (i+1))) (Vt V' : PointSpace Λ (T.Kf (i+1))),
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt → IsStableOnCube V t B T (i+1) s' → IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') →
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) V' → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver V' Vt →
    IsCoherentIdeal Vt (pullback (T.X' (i+1)).F.X s') ∧ IsOpenSubspace V' (normalizedBlowup Vt (pullback (T.X' (i+1)).F.X s'))

def ExistsBoundaryPointOverGaussPoint (i : ℕ) : Prop :=
  ∀ V' : PointSpace Λ (T.Kf (i+1)), StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) V' →
    ∀ P ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V', ∀ u ∈ (T.X' (i+1)).F.normSphere, P.LiesOver u →
      ∃ P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V', P₁.LiesOver (gaussPoint V t B.N (T.X' (i+1)) u)

def StableIdealNormConstantOnGaussBall (i : ℕ) : Prop :=
  ∀ (w : LocalSeminorm Λ (T.Kf 0)) (ε : ℝ) (Ψ : IdealSheaf Λ (T.Kf 0)) (mm s' : IdealSheaf Λ (T.Kf (i+1))) (Vt V' : PointSpace Λ (T.Kf (i+1))),
    w ∈ (T.X' 0).F.normSphere → 0 < ε → IsStableOnCube V t B T 0 Ψ → (∀ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) →
    HasSmallDefect V t T (normalizedBlowup (T.X' 0).F.X Ψ) w ε →
    IsCoherentIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (T.X' (i+1)).F.G.IsHomogeneousIdeal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm →
    (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ), IsMonomialIdealAt (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) mm R) →
    IsOpenSubspace Vt (normalizedBlowup (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.blowupLogRegularLocus (T.X' (i+1)).F (StablePrincipalization.pullbackAlongTower T (i+1) Ψ)) mm) →
    StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) Vt →
    IsStableOnCube V t B T (i+1) s' → IsOpenSubspace V' (normalizedBlowup (T.X' (i+1)).F.X s') → StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) V' →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver V' Vt →
    ∀ u ∈ (T.X' (i+1)).F.normSphere,
      (∀ J, IsStableOnCube V t B T 0 J → idealNorm (T.X' 0).F.X J (StablePrincipalization.restrictToBase T (i+1) u) = idealNorm (T.X' 0).F.X J w) →
      ∀ P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V', P₁.LiesOver (gaussPoint V t B.N (T.X' (i+1)) u) →
      ∀ r : ℝ, 0 < r → r < Real.exp (-(2 * ε)) →
      ∀ Q, InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) (U := Vt) (AlgHom.id Λ (T.Kf (i+1))) P₁ Q r.toNNReal true →
        untiltIdealNorm Vt (pullback (T.X' (i+1)).F.X s') Q = untiltIdealNorm Vt (pullback (T.X' (i+1)).F.X s') P₁

def InvertibleMonomialNormEqAtGaussPoint (i : ℕ) : Prop :=
  ∀ (V' : PointSpace Λ (T.Kf (i+1))) (Jc : IdealSheaf Λ (T.Kf (i+1))), StablePrincipalization.IsChainDomain V t (some B.N) (T.X' (i+1)) V' →
    Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsInvertibleMonomialIdeal (T.X' (i+1)).F V' Jc → ∀ u ∈ (T.X' (i+1)).F.normSphere, ∀ P P₁ : UntiltPoint V Λ (T.Kf (i+1)) t,
      P ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V' → P₁ ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V' → P.LiesOver u →
      P₁.LiesOver (gaussPoint V t B.N (T.X' (i+1)) u) → untiltIdealNorm V' Jc P₁ = untiltIdealNorm V' Jc P
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianIdealPropertyOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, StablePrincipalization.JacobianIsInvertibleMonomialIdeal V t (T.X' i).F

def JacobianBoundInputsOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      ∀ i, IsOpenInBlowupOfStableIdeal V t T i ∧ ExistsBoundaryPointOverGaussPoint V t T i ∧ StableIdealNormConstantOnGaussBall V t T i ∧ InvertibleMonomialNormEqAtGaussPoint V t T i
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
