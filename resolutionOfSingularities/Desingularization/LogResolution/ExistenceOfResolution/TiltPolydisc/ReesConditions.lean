import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MatchedPolynomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGeneratorsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
section
open NNReal
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Algebra Λ (WittVector p O)]
    (R : Subalgebra Λ K) (T : Finset K) (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) : Prop :=
  ∀ (d : ℕ) (h : K), h ∈ R → h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set K) ^ d : Submodule R K) : Set K) →
    P₁.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P₁ T ^ d → P₂.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P₂ T ^ d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {kb Kb : Type u} [CommRing kb] [Field Kb] [Algebra kb Kb]
    (R : Subalgebra kb Kb) (T : Finset Kb) (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) : Prop :=
  ∀ (d : ℕ) (h : Kb), h ∈ R → h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure R ((Submodule.span R (T : Set Kb) ^ d : Submodule R Kb) : Set Kb) →
    τ₁.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τ₁ T ^ d → τ₂.seminorm h < _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τ₂ T ^ d

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DoubleChartTubeHypotheses (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {Λ K kb Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing kb] [Field Kb]
    [Algebra kb Kb] [Algebra Λ (WittVector p O)] [Algebra kb O] {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj)
    (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (Tb : Finset Kb) : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R ⊆ F.X ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb ⊆ Fb.X ∧ Function.Surjective red ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D ∧
  (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πR : D.R) : K)}) ∧
  (∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback Fb.X Fb.π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {((D.πRb : D.Rb) : Kb)}) ∧
  D.IsMatchedWithPolyCondition V T Tb

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesConditionOfTilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DoubleChartTubeHypotheses V F Fb red D T Tb →
    ∀ (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb), D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τ₁ τ₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T P₁ P₂

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesConditionOfUntilt (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (jj : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb), _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DoubleChartTubeHypotheses V F Fb red D T Tb →
    ∀ (P₁ P₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τ₁ τ₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb), D.Corresponds V P₁ τ₁ → D.Corresponds V P₂ τ₂ →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T P₁ P₂ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltReesCondition D.Rb Tb τ₁ τ₂

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesPrimesConstantOnPolydisc (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (ρ : Fin D.n → ℝ) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K)
    (j : D.S →+* WittVector p O),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → (∀ f ∈ T, f ∈ D.R) → (∃ f ∈ T, f ≠ 0) → D.IsChartLiftOf V P j → (∀ i, 0 < ρ i ∧ ρ i ≤ 1) →
    (∀ Q j', D.IsChartLiftOf V Q j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm Q T = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T) →
    ∀ Q j', D.IsChartLiftOf V Q j' → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MemUntiltPolydisc (V := V) D.C j j' ρ → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T P Q ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltReesCondition D.R T Q P

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltIntegralClosureOfNormBound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset K) (d : ℕ) (h : K),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.R → Function.Surjective red → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D → (∀ f ∈ T, f ∈ D.R) →
    (∃ m : ℕ, ∃ c : T → K, ((D.πR : K)) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ D.R) → h ∈ D.R →
    (∀ P j, D.IsChartLiftOf V P j → P.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.untiltMaxNorm P T ^ d) →
    h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.R ((Submodule.span D.R (T : Set K) ^ d : Submodule D.R K) : Set K)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltIntegralClosureOfNormBound (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod V →
  ∀ (K Kb : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb) (T : Finset Kb) (d : ℕ) (h : Kb),
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart D.Rb → Function.Surjective red → _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsReductionCompatible V red D → (∀ f ∈ T, f ∈ D.Rb) →
    (∃ m : ℕ, ∃ c : T → Kb, ((D.πRb : Kb)) ^ m = ∑ f : T, c f * f ∧ ∀ f, c f ∈ D.Rb) → h ∈ D.Rb →
    (∀ τP τ, D.IsChartTiltOf V τP τ → τP.seminorm h ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltMaxNorm τP T ^ d) →
    h ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealIntegralClosure D.Rb ((Submodule.span D.Rb (T : Set Kb) ^ d : Submodule D.Rb Kb) : Set Kb)

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ReesConditions
