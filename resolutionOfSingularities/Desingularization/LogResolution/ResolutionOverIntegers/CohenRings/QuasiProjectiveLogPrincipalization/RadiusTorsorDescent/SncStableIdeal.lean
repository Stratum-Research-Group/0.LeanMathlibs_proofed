import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K} (T : CubeTower B.F)

def HasSmallDefect (Θ : PointSpace Λ (T.Kf 0)) (w : LocalSeminorm Λ (T.Kf 0)) (ε : ℝ) : Prop :=
  ∃ A : Subalgebra Λ (T.Kf 0), Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ (T.X' 0).F.X ∧
    (∃ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, (gaussPoint V t B.N (T.X' 0) w).IsCentredAt R) ∧
    ∀ P : UntiltPoint V Λ (T.Kf 0) t, P.LiesOver (gaussPoint V t B.N (T.X' 0) w) → ∀ Q,
      InBall (p := p) (π := StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) (U := Θ) (AlgHom.id Λ (T.Kf 0)) P Q
        (Real.exp (-(2 * ε))).toNNReal true →
      ∀ h ∈ A, h ≠ 0 → ∃ b : O, b ≠ 0 ∧ IsCloseToTeichmuller P h b ∧ IsCloseToTeichmuller Q h b

def ExistsSncStableIdealWithSmallDefect : Prop :=
  ∀ w ∈ (T.X' 0).F.normSphere, ∀ ε : ℝ, 0 < ε → ∃ Ψ : IdealSheaf Λ (T.Kf 0), IsStableOnCube V t B T 0 Ψ ∧
    (∀ R ∈ normalizedBlowup (T.X' 0).F.X Ψ, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) ∧
    HasSmallDefect V t T (normalizedBlowup (T.X' 0).F.X Ψ) w ε

def JacobianNormLowerBound (i : ℕ) : Prop :=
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
    ∀ P ∈ boundaryPoints (Vp := V) (t := t) (T.X' (i+1)).F V',
      (∃ u ∈ (T.X' (i+1)).F.normSphere, P.LiesOver u ∧
        ∀ J, IsStableOnCube V t B T 0 J → idealNorm (T.X' 0).F.X J (StablePrincipalization.restrictToBase T (i+1) u) = idealNorm (T.X' 0).F.X J w) →
      ∀ a, StablePrincipalization.IsJacobianNormAt V t (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) Vt V' P a →
      ∀ n : ℕ, (∀ R ∈ (T.X' (i+1)).F.X, (1 : T.Kf (i+1)) ∉ StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1)) R → ∃ δ ≤ n, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) →
      ∀ r : ℝ, 0 < r → r < Real.exp (-(2 * ε)) → r ^ n ≤ a

def ExistsSncStableIdealPrincipalizing : Prop :=
  ∀ s₁ J : IdealSheaf Λ (T.Kf 0), IsStableOnCube V t B T 0 s₁ → (∀ R ∈ normalizedBlowup (T.X' 0).F.X s₁, IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R) →
    IsStableOnCube V t B T 0 J → ∃ s', IsStableOnCube V t B T 0 s' ∧
      (∀ R ∈ normalizedBlowup (T.X' 0).F.X s', IsStrictNormalCrossingsPrincipal (StablePrincipalization.pulledBoundaryIdeal (T.X' 0)) R ∧ IsPrincipalAt (pullback (T.X' 0).F.X J) R) ∧
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver (normalizedBlowup (T.X' 0).F.X s') (normalizedBlowup (T.X' 0).F.X s₁)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsSncStableIdealWithSmallDefectOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ExistsSncStableIdealWithSmallDefect V t T

def JacobianNormLowerBoundOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, JacobianNormLowerBound V t T i

def ExistsSncStableIdealPrincipalizingOnAllBases : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ExistsSncStableIdealPrincipalizing V t T
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
