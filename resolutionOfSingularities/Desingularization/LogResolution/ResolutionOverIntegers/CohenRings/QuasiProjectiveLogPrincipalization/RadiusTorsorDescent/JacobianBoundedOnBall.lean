import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.JacobianBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization (LiesOver frameBoundaryIdeal IsSncInvariantOpen)
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable (Vp : PerfectCompleteValuation p O) {m : ℕ} (t : Fin m → Λ) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j)

def JacobianMultiplicativeAndBoundedOnBall : Prop :=
  MonicPolynomialsHaveRoots Vp →
    (∀ V W W₂ : PointSpace Λ K, IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsSncInvariantOpen F W₂ → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W V → Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.LiesOver W₂ W →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W₂, ∀ a b, StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) W W₂ P b →
        StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W₂ P (a * b)) ∧
    ∀ (V W : PointSpace Λ K) (I : IdealSheaf Λ K), IsSncInvariantOpen F V → IsSncInvariantOpen F W → IsCoherentIdeal V I → IsOpenSubspace W (normalizedBlowup V I) →
      ∀ P ∈ boundaryPoints (Vp := Vp) (t := t) F W, ∀ r : ℝ, 0 < r → r ≤ 1 →
        (∀ Q, InBall (p := p) (π := frameBoundaryIdeal F) (U := V) (AlgHom.id Λ K) P Q r.toNNReal true →
          untiltIdealNorm V I Q = untiltIdealNorm V I P) →
        ∀ n : ℕ, (∃ R ∈ W, IsCenter P R ∧ ∃ δ ≤ n, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.DimAddPDegreeEq p R δ) →
          ∀ a, StablePrincipalization.IsJacobianNormAt Vp t (frameBoundaryIdeal F) V W P a → r ^ n ≤ a

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def JacobianMultiplicativeAndBoundedOnBallAtAllTowerLevels : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B → ∀ i, JacobianMultiplicativeAndBoundedOnBall V t (T.X' i).F

def JacobianPropertiesAtBaseFrames : Prop := FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] (O : Type u) [CommRing O] [CharP O p]
    [PerfectRing O p] (V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase Λ K)
    (T : CubeTower B.F), BaseGermAxioms V t B T → IsGoodPerfectValuation Λ p κ t V B → IsAdmissibleBase Λ p t B →
      StablePrincipalization.JacobianIsInvertibleMonomialIdeal V t (T.X' 0).F ∧ JacobianMultiplicativeAndBoundedOnBall V t (T.X' 0).F ∧ StablePrincipalization.BallLemmaForJacobian V t (T.X' 0).F
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization
