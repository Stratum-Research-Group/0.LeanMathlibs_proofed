import Desingularization.LogResolution.StableChartRefinement.EvalSecondChart
import Desingularization.LogResolution.StableChartRefinement.BallPointExtension
import Desingularization.LogResolution.StableChartRefinement.ScaledParameterNorms
import Desingularization.LogResolution.StableChartRefinement.EvaluationOnAdjoin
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
import Desingularization.LocalUniformization.PerfectBaseField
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
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.GaussExtension
import Desingularization.LogResolution.StableChartRefinement.AdjoinVariables
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MonomialElements
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
namespace SecondChartExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem norm_secondScale_mul_div_gaussVariable_lt_one (Y : PushedValuationWithFamilies X) (x : Ω) (hx : ‖x‖ ≤ 1) : ‖((X.ν₂ : K) : Ω) * (x / Y.u)‖ < 1 := by
  have hu : (0 : ℝ) < ‖Y.u‖ := norm_pos_iff.mpr (gaussVariable_ne_zero Y)
  have hρ : (1 : ℝ) < X.ρ * ‖Y.u‖ := by
    have := Y.ru_gt; rw [← nnnorm_gaussVariable Y] at this; exact_mod_cast this
  have hν : (X.ρ : ℝ) * ‖((X.ν₂ : K) : Ω)‖ ≤ 1 := by
    have := X.ν_le.1; exact_mod_cast this
  have hρ0 : (0 : ℝ) < X.ρ := by
    have := X.ρ_gt; exact_mod_cast (zero_lt_one.trans this)
  rw [norm_mul, norm_div]
  have h1 : ‖x‖ / ‖Y.u‖ ≤ 1 / ‖Y.u‖ := div_le_div_of_nonneg_right hx hu.le
  have h2 : ‖((X.ν₂ : K) : Ω)‖ * (1 / ‖Y.u‖) < 1 := by
    rw [mul_one_div, div_lt_one hu]
    by_contra h; have h := not_lt.mp h
    nlinarith [norm_nonneg ((X.ν₂ : K) : Ω)]
  exact (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)).trans_lt h2

noncomputable def restrictSecondChart (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S) :
    X.C₂.R →ₐ[k] S where
  toFun f := ⟨ϑ ⟨f, hK f f.2⟩, hm f f.2⟩
  map_one' := Subtype.ext ϑ.map_one
  map_mul' f g := Subtype.ext (ϑ.map_mul ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  map_zero' := Subtype.ext ϑ.map_zero
  map_add' f g := Subtype.ext (ϑ.map_add ⟨f, hK f f.2⟩ ⟨g, hK g g.2⟩)
  commutes' c := Subtype.ext (ϑ.commutes c)

theorem coe_restrictSecondChart (Z : GaussExtension Y) (ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (S : Subalgebra k Ω)
    (hK : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hm : ∀ (f : Ω) (h : f ∈ X.C₂.R), ϑ ⟨f, hK f h⟩ ∈ S)
    (f : X.C₂.R) : ((restrictSecondChart Z ϑ S hK hm f : S) : Ω) = ϑ ⟨f, hK f f.2⟩ := rfl

end SecondChartExtension
end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
