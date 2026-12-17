import Desingularization.LogResolution.StableChartRefinement.ScaledParameters
import Desingularization.HenselianFunctions.HenselianFunctionAxioms
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartInclusions
import Desingularization.HenselianFunctions.TranslationDynamics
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
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace FourthChartPoint

abbrev pointFourthChart (Y : PushedValuationWithFamilies X) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)

theorem isAdmissible_maximalIdealMvPolynomial_pointFourthChart : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (pointFourthChart Y) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun i => ?_)
  · have h0 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one (coe_mem_centerRing r)
    exact_mod_cast h0
  · have h' : ‖((r : K) : Ω)‖₊ < 1 := h
    exact_mod_cast h'
  · have h1 := nnnorm_scaledParameters_le_radius (Y := Y) i
    have h2 := X.ν_le.2.2
    have h3 : ‖((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)‖₊ ≤ 1 := by
      rw [nnnorm_mul]
      calc ‖((X.ν₄ : K) : Ω)‖₊ * ‖Y.s' i / Y.u‖₊ ≤ ‖((X.ν₄ : K) : Ω)‖₊ * X.ρ := by
            gcongr; exact h1
        _ = X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_comm _ _
        _ ≤ 1 := h2
    exact_mod_cast h3

def inclusionThirdToFourth (b : centerSubring X.C₃) : centerSubring X.C₄ := ⟨(b : K), X.h₄.le.1.1 (coe_mem_centerRing b)⟩

theorem embedding_eq_fourthPointMap (b : centerSubring X.C₃) : Y.Q (inclusion le_sup_left (b : K)) = X.T₄ (pointFourthChart Y) b :=
  Y.Q_eq b _ (by rw [IntermediateField.coe_inclusion])

theorem pointFourthChart_C (b : centerSubring X.C₃) : pointFourthChart Y (MvPolynomial.C (inclusionThirdToFourth b)) = ((b : K) : Ω) := by
  rw [pointFourthChart, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]; rfl

end FourthChartPoint

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.FourthChartPoint in
theorem norm_embedding_sub_lt_one [CompleteSpace Ω] [IsAlgClosed Ω] (b : centerSubring X.C₃) :
    ‖Y.Q (inclusion le_sup_left (b : K)) - ((b : K) : Ω)‖ < 1 := by
  have hf := X.h₄.hf b (inclusionThirdToFourth b) rfl
  have hR := (IsPresentedFunction.existsUnique_henselSolution_and_approx.{u}.2.1 (MvPolynomial (Fin X.e) (centerSubring X.C₄)) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e))
  have h := (hR.2.2.2.2.1 _ _ hf (pointFourthChart Y) isAdmissible_maximalIdealMvPolynomial_pointFourthChart).1
  rw [pointFourthChart_C] at h
  rw [embedding_eq_fourthPointMap]
  exact h

open Desingularization.LogResolution.PushedBall.ChartDynamics.UnitBallMoves.FourthChartPoint in
theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] [IsAlgClosed Ω] (b : centerSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω)) :
    ‖Y.Q (inclusion le_sup_left (b : K))‖ = ‖((b : K) : Ω)‖ := by
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b (inclusionThirdToFourth b) rfl hb
  have hR := (IsPresentedFunction.existsUnique_henselSolution_and_approx.{u}.2.1 (MvPolynomial (Fin X.e) (centerSubring X.C₄)) Ω (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e))
  have h1 := (hR.2.2.2.2.1 _ _ hy (pointFourthChart Y) isAdmissible_maximalIdealMvPolynomial_pointFourthChart).1
  rw [map_one] at h1
  have hy1 : ‖y (pointFourthChart Y)‖ = 1 := by
    have e1 : y (pointFourthChart Y) = (y (pointFourthChart Y) - 1) + 1 := by ring
    have e2 : (1 : Ω) = (1 - y (pointFourthChart Y)) + y (pointFourthChart Y) := by ring
    have a1 := IsUltrametricDist.norm_add_le_max (y (pointFourthChart Y) - 1) (1 : Ω)
    have a2 := IsUltrametricDist.norm_add_le_max (1 - y (pointFourthChart Y)) (y (pointFourthChart Y))
    rw [← e1, norm_one] at a1
    rw [← e2, norm_one, norm_sub_rev] at a2
    apply le_antisymm
    · exact a1.trans (max_le h1.le le_rfl)
    · rcases le_max_iff.1 a2 with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
  rw [embedding_eq_fourthPointMap, hT (pointFourthChart Y) isAdmissible_maximalIdealMvPolynomial_pointFourthChart, pointFourthChart_C, norm_mul, hy1, mul_one]

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
