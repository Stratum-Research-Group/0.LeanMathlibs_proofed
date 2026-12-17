import Desingularization.LogResolution.StableChartRefinement.AdmissiblePoint
import Desingularization.LogResolution.StableChartRefinement.ClosedUnitBallHenselization
import Desingularization.LogResolution.StableChartRefinement.MovedGround.PushedHenselization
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
import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.ValuationCharts.NewtonPolynomial
import Desingularization.LogResolution.AbhyankarInequality.HenselizationField
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctions
import Desingularization.LogResolution.StableChartRefinement.PushedPoint
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.MovedGround.MovedGround
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

theorem comp_evalPoint {Ω : Type u} [NormedField Ω] {R : Type u} [CommRing R] {e : ℕ} (j : Ω →+* Ω) (π : R →+* Ω)
    (σ : Fin e → Ω) : j.comp (Desingularization.HenselianFunctions.evalPoint π σ) = Desingularization.HenselianFunctions.evalPoint (j.comp π) (fun i => j (σ i)) := by
  apply RingHom.ext
  intro q
  exact eval₂_comp_left j π σ q

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_thetaPush_of_isometry (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (bb : Bool) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (P P' : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖pushedPoint Y f‖) (x x' : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hPointCompat : ∀ r : K, j (P r) = P' r) (hxx : ∀ i, j (x i) = x' i) (hu : j Y.u = Y.u) (b : centerSubring X.C₁) :
    j (thetaPush X bb P Y.u x b) = thetaPush X bb P' Y.u x' b := by
  have hadm := isAdmissible_evalPoint_restrictPoint Y hF P hP x hx
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ bb).le.1.1
  have hhf := (X.h₂ bb).hf b ⟨(b : K), hC12 b.2⟩ rfl
  have hequi := apply_comp_isometry hhf _ hadm (j : Ω →+* Ω) hj
  simp only [thetaPush]
  change (j : Ω →+* Ω) _ = _
  rw [← hequi, comp_evalPoint]
  have e1 : (j : Ω →+* Ω).comp (restrictPoint P (centerSubring X.C₂)) = restrictPoint P' (centerSubring X.C₂) :=
    RingHom.ext fun r => hPointCompat r
  have e2 : (fun i => (j : Ω →+* Ω) (restrictPoint P (centerSubring X.C₂) X.ν₂ * (x i / Y.u))) =
      fun i => restrictPoint P' (centerSubring X.C₂) X.ν₂ * (x' i / Y.u) := by
    funext i
    rw [map_mul, map_div₀]
    change j (P _) * (j (x i) / j Y.u) = _
    rw [hPointCompat, hxx, hu]
    rfl
  rw [e1, e2]

theorem thetaPush_mem_henselizationOver (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (bb : Bool) (P : K →ₐ[k] Ω) (hP : ∀ f, ‖P f‖ = ‖pushedPoint Y f‖) (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1)
    (M : IntermediateField k Ω) (hPM : ∀ r : K, P r ∈ M) (hxM : ∀ i, x i ∈ M) (huM : Y.u ∈ M) (b : centerSubring X.C₁) :
    thetaPush X bb P Y.u x b ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver (movedGround κg P) (normValuation Ω) M :=
  Desingularization.LogResolution.PushedBall.PushedHenselization.ThetaPushHenselization.thetaPush_mem_henselizationOver hw Y hF bb P hP x hx M hPM hxM huM b

end

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω}

noncomputable def toFieldRange (P : K →ₐ[k] Ω) : K →ₐ[k] P.fieldRange :=
  (Subalgebra.inclusion (le_of_eq (AlgHom.fieldRange_toSubalgebra P).symm)).comp
    (AlgEquiv.ofInjectiveField P : K →ₐ[k] P.range)

theorem coe_toFieldRange (P : K →ₐ[k] Ω) (f : K) : ((toFieldRange P f : P.fieldRange) : Ω) = P f := rfl

theorem algHom_ext_of_eq_on_centerSubring (C : ValuationChart (normValuation Ω) K) (φ ψ : K →ₐ[k] Ω) (h : ∀ b : centerSubring C, φ b = ψ b) : φ = ψ := by
  ext f
  obtain ⟨g, h', rfl⟩ := exists_eq_div_centerSubring C f
  rw [map_div₀, map_div₀, h, h]
end
end Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
