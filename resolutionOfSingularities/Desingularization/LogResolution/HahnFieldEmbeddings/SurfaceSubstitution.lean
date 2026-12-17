import Desingularization.LogResolution.StableChartRefinement.SpecializationCharts
import Desingularization.LogResolution.StableChartRefinement.GaussVariableNorm
import Desingularization.LogResolution.StableChartRefinement.RestrictedPowerSeriesGaussNorm
import Desingularization.LogResolution.StableChartRefinement.HenselianRestrictedPowerSeries
import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts
import Desingularization.LogResolution.StableChartRefinement.GroundSubfieldInCharts
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
import Desingularization.LogResolution.StableChartRefinement.PushedPointData
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def centerSubringConstant (C : ValuationChart (normValuation Ω) K) (c : k) : centerSubring C :=
  ⟨algebraMap k K c, by
    show ((algebraMap k K c : K) : Ω) ∈ C.R
    simpa using C.R.algebraMap_mem c⟩

theorem coe_centerSubringConstant (C : ValuationChart (normValuation Ω) K) (c : k) : (((centerSubringConstant C c : centerSubring C) : K) : Ω) = algebraMap k Ω c := by
  simp [centerSubringConstant]

noncomputable def centerSubringAlgebraMap (C : ValuationChart (normValuation Ω) K) : k →+* centerSubring C where
  toFun := centerSubringConstant C
  map_one' := Subtype.ext (by simp [centerSubringConstant])
  map_mul' x y := Subtype.ext (by simp [centerSubringConstant])
  map_zero' := Subtype.ext (by simp [centerSubringConstant])
  map_add' x y := Subtype.ext (by simp [centerSubringConstant])

theorem centerSubringAlgebraMap_apply (C : ValuationChart (normValuation Ω) K) (c : k) : centerSubringAlgebraMap C c = centerSubringConstant C c := rfl

noncomputable def surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    MvPolynomial (Fin e) (centerSubring C) →+* MvPolynomial (Fin 2) (centerSubring C) :=
  eval₂Hom MvPolynomial.C fun i => Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i) * X 0

theorem map_maximalIdealMvPolynomial_surfaceSubstitution_le (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) :
    (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) e).map (surfaceSubstitution C c) ≤ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C) 2 := by
  rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.map_span, Ideal.span_le]
  rintro _ ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  exact Ideal.subset_span ⟨r, hr, by simp [surfaceSubstitution]⟩

theorem evalPoint_comp_surfaceSubstitution (C : ValuationChart (normValuation Ω) K) {e : ℕ} (c : Fin e → Polynomial k) (t ω : Ω) :
    (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) ![t, ω]).comp (surfaceSubstitution C c) =
      Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring C)) fun i => Polynomial.aeval ω (c i) * t := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp only [surfaceSubstitution, Desingularization.HenselianFunctions.evalPoint, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, eval₂_mul]
    rw [show eval₂ (restrictPoint K.val (centerSubring C)) ![t, ω] (Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i)) =
      (eval₂Hom (restrictPoint K.val (centerSubring C)) ![t, ω]) (Polynomial.eval₂ (MvPolynomial.C.comp (centerSubringAlgebraMap C)) (X 1) (c i)) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    rw [Polynomial.aeval_def]
    congr 1
    · ext x; simp [restrictPoint_apply, centerSubringAlgebraMap_apply, coe_centerSubringConstant]
    · simp

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution

namespace Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

theorem firstChart_centerRing_le_secondChart_centerRing (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1

def firstToSecondCenterSubring (X : ChartTower p K a FF ℓA) (b : centerSubring X.C₁) : centerSubring X.C₂ := ⟨(b : K), firstChart_centerRing_le_secondChart_centerRing X b.2⟩

theorem secondPointMap_evalPoint_zero (X : ChartTower p K a FF ℓA) :
    X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) 0) = restrictPoint (X.Θ.act K.val 0) (centerSubring X.C₁) := by
  have hact := (X.h₂ true).act K.val 0 (fun f => rfl) (fun l => by simp)
  have e0 : (fun l => K.val (X.ν₂ : K) * (0 : Fin X.e → Ω) l) = (0 : Fin X.e → Ω) := by funext; simp
  rw [e0] at hact
  simpa using hact

theorem exists_hasSum_secondPointMap_polynomialPoint [CompleteSpace Ω] [IsAlgClosed Ω] (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (c : Fin X.e → Polynomial k)
    (b : centerSubring X.C₁) :
    ∃ γ : (Fin 2 →₀ ℕ) → Ω, (∀ d, γ d ∈ closure (K : Set Ω)) ∧ Tendsto γ cofinite (𝓝 0) ∧
      ∀ t ω : Ω, ‖t‖ ≤ 1 → ‖ω‖ ≤ 1 →
        HasSum (fun d => γ d * ∏ i, ![t, ω] i ^ d i)
          (X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₂)) fun i => Polynomial.aeval ω (c i) * t) b) := by
  have hf := GroundSubfield.isPresentedFunctionWithResidue_secondChart X true b (firstToSecondCenterSubring X b) rfl
  have hg := IsPresentedFunction.comp_ringHom (g' := groundPolynomial (groundComapSubfield κg K) (centerSubring X.C₂) 2) (J := Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₂) 2) (surfaceSubstitution X.C₂ c)
    (fun x hx => map_maximalIdealMvPolynomial_surfaceSubstitution_le X.C₂ c (Ideal.mem_map_of_mem _ hx))
    (IsPresentedFunction.isGround_groundPolynomial_of_map_C (GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X) le_rfl _ fun r => by rw [surfaceSubstitution, eval₂Hom_C]; rfl) hf
  obtain ⟨cc, h1, -, ht, hs⟩ := GroundSubfield.exists_hasSum_expansion_on_fiber (v := Desingularization.restrict (normValuation Ω) K) ((IsPresentedFunction.isGround_groundIn_iff (GroundSubfield.groundComapSubfield_le_centerSubring_secondChart X)).2 (GroundSubfield.isFFiniteSubfield_groundComapSubfield X)) hg
    (restrictPoint K.val (centerSubring X.C₂)) (isAdmissible_restrictPoint X.C₂).1 (fun r hr => (isAdmissible_restrictPoint X.C₂).2 r (Ideal.subset_span hr)) K.toSubfield
    (fun x => (x : K).2)
  refine ⟨cc, h1, ht, fun t ω ht1 hω1 => ?_⟩
  have h := hs ![t, ω] (fun i => by fin_cases i <;> simpa)
  rw [evalPoint_comp_surfaceSubstitution] at h
  exact h

end Desingularization.LogResolution.AdditiveWords.SurfaceSubstitution
