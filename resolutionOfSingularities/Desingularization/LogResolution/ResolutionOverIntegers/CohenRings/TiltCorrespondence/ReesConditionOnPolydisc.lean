import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.PrincipalBoundaryCenterComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesCondition {V : PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {m : ℕ} {t : Fin m → Λ}
    (R : Subalgebra Λ K) (T : Finset K) (P₁ P₂ : UntiltPoint V Λ K t) : Prop :=
  ∀ (d : ℕ) (h : K), h ∈ R → h ∈ idealIntegralClosure R ((Submodule.span R (T : Set K) ^ d : Submodule R K) : Set K) →
    P₁.seminorm h < untiltMaxNorm P₁ T ^ d → P₂.seminorm h < untiltMaxNorm P₂ T ^ d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesCondition {V : PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
    (R : Subalgebra kb Kb) (T : Finset Kb) (τ₁ τ₂ : TiltPoint V kb Kb) : Prop :=
  ∀ (d : ℕ) (h : Kb), h ∈ R → h ∈ idealIntegralClosure R ((Submodule.span R (T : Set Kb) ^ d : Submodule R Kb) : Set Kb) →
    τ₁.seminorm h < tiltMaxNorm τ₁ T ^ d → τ₂.seminorm h < tiltMaxNorm τ₂ T ^ d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.DoubleChartTubeHypotheses (V : PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] {m : ℕ} (t : Fin m → Λ) {jj : ℕ} (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj)
    (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) : Prop :=
  Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ spec D.R ⊆ F.X ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb ∧ spec D.Rb ⊆ Fb.X ∧ Function.Surjective red ∧
  IsReductionCompatible V red D ∧
  (∀ R ∈ spec D.R, pullback F.X F.π R = spanIn R {((D.πR : D.R) : K)}) ∧
  (∀ R ∈ spec D.Rb, pullback Fb.X Fb.π R = spanIn R {((D.πRb : D.Rb) : Kb)}) ∧
  D.IsMatchedWithPolyCondition V t T Tb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltReesConditionOfTilt (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb), DoubleChartTubeHypotheses V t F Fb red D T Tb →
    ∀ (P₁ P₂ : UntiltPoint V Λ K t) (τ₁ τ₂ : TiltPoint V kb Kb), D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      TiltReesCondition D.Rb Tb τ₁ τ₂ → UntiltReesCondition D.R T P₁ P₂

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltReesConditionOfUntilt (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : EquivariantBoundaryVariety Λ K jj) (Fb : EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb), DoubleChartTubeHypotheses V t F Fb red D T Tb →
    ∀ (P₁ P₂ : UntiltPoint V Λ K t) (τ₁ τ₂ : TiltPoint V kb Kb), D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      UntiltReesCondition D.R T P₁ P₂ → TiltReesCondition D.Rb Tb τ₁ τ₂

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ReesPrimesConstantOnPolydisc (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset K) (ρ : Fin D.n → ℝ) (P : UntiltPoint V Λ K t) (j : D.S →+* WittVector p O),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → (∀ f ∈ T, f ∈ D.R) → (∃ f ∈ T, f ≠ 0) → D.IsChartLift V P j → (∀ i, 0 < ρ i ∧ ρ i ≤ 1) →
    (∀ (Q : UntiltPoint V Λ K t) j', D.IsChartLift V Q j' → InOpenPolydiscUntilt (V := V) D.C j j' ρ → untiltMaxNorm Q T = untiltMaxNorm P T) →
    ∀ (Q : UntiltPoint V Λ K t) j', D.IsChartLift V Q j' → InOpenPolydiscUntilt (V := V) D.C j j' ρ → UntiltReesCondition D.R T P Q ∧ UntiltReesCondition D.R T Q P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.UntiltIntegralClosureOfNormBound (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset K) (d : ℕ) (h : K),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → Function.Surjective red → IsReductionCompatible V red D → (∀ f ∈ T, f ∈ D.R) →
    (∃ m : ℕ, ∃ c : T → K, ((D.πR : K)) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ D.R) → h ∈ D.R →
    (∀ (P : UntiltPoint V Λ K t) j, D.IsChartLift V P j → P.seminorm h ≤ untiltMaxNorm P T ^ d) →
    h ∈ idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltIntegralClosureOfNormBound (V : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    {red₀ : Λ →+* kb} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ} (_hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s t φ) : Prop :=
  MonicPolynomialsHaveRoots V → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (red : Λ →+* kb) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb) (T : Finset Kb) (d : ℕ) (h : Kb),
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → Function.Surjective red → IsReductionCompatible V red D → (∀ f ∈ T, f ∈ D.Rb) →
    (∃ m : ℕ, ∃ c : T → Kb, ((D.πRb : Kb)) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ D.Rb) → h ∈ D.Rb →
    (∀ τP τ, D.IsChartForm V τP τ → τP.seminorm h ≤ tiltMaxNorm τP T ^ d) →
    h ∈ idealIntegralClosure D.Rb ((Submodule.span D.Rb (T : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
