import Desingularization.LogResolution.StableChartRefinement.UniformlyNearOfCloseStatements
import Desingularization.LogResolution.StableChartRefinement.ThetaPushNearPushedPoint
import Desingularization.LogResolution.StableChartRefinement.PolynomialValues
import Desingularization.LogResolution.StableChartRefinement.ThetaExtensionCompatibility
import Desingularization.LogResolution.StableChartRefinement.FourthChartAdmissibility
import Desingularization.LogResolution.StableChartRefinement.ThetaPushDefs
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.HenselianFunctions.HenselianFunction
import Desingularization.HenselianFunctions.HenselSystemConditions
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionComp
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.TaylorTwist
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.CompletionExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PresentationExtension
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitFunctionClosure
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.SharpPresentation
import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.Overconvergence
import Desingularization.LogResolution.ValuationCharts.Monomials
import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
import Desingularization.LogResolution.StableChartRefinement.ChartAtlas
import Desingularization.LogResolution.StableChartRefinement.ExtensionData
import Desingularization.LogResolution.StableChartRefinement.ChartPointTower
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.AbhyankarInequality.ValuedFieldProperties
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
import Desingularization.LogResolution.ValuationCharts.PrimeSubfield
import Desingularization.LogResolution.ValuationCharts.PositiveBasisChange
import Desingularization.LogResolution.ValuationCharts.ChartProperties
import Desingularization.LogResolution.ValuationCharts.CenterSubalgebra
import Desingularization.LogResolution.ValuationCharts.ResidueTranscendence
import Desingularization.LogResolution.ValuationCharts.CenterLocalization
import Desingularization.LogResolution.LocalMonomialization.ValuationCharts
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
import Desingularization.RegularLocalRing.RegularLocalRingIsDomain
import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModels
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
import Desingularization.LogResolution.FFiniteResolution.PBasis.KaehlerBasisOfPBasis
import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialDenominators
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts
import Desingularization.LogResolution.ThickLocalUniformization.PSpansWithinLocalization
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRange
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.PthPowerSubfield.PthPowerSubfield
import Desingularization.LogResolution.ValuationCharts.LogValues
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ValuationNormedField
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogJacobianNormBounds
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.GaussTuples
import Desingularization.LogResolution.FFiniteResolution.PBasis.PCombinations
import Desingularization.LogResolution.FFiniteResolution.PBasis.FrobeniusFieldRangeFinrank
import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisPropositions
import Desingularization.LogResolution.StableChartRefinement.StableChartsCofinal
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
import Desingularization.LogResolution.StableChartRefinement.ChartInclusions
import Desingularization.HenselianFunctions.TranslationDynamics
import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.GroundFieldCorank
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ValuationClosure
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
import Desingularization.LogResolution.ThickLocalUniformization.NondegenerateZero
import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionComposition
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationDefs
import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
import Desingularization.LogResolution.ThickLocalUniformization.LocalHenselizationCenterSubring
import Desingularization.LogResolution.ThickLocalUniformization.CenterLocalization
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem pointLevel_antitone (X : ChartTower p K a FF ℓA) {l l' : ℕ} (h : l ≤ l') : X.Lev l' ⊆ X.Lev l := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact (X.lev_anti _).trans ih

theorem centerSubalgebraAdjoin_mono {C C' : ValuationChart (normValuation Ω) K} (h : C.R ≤ C'.R) : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a := by
  rintro z ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, sup_le_sup_right h _ hg, h', sup_le_sup_right h _ hh, h1, rfl⟩

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) : C.R ≤ centerSubalgebraSupAdjoin C a := fun f hf =>
  ⟨f, (le_sup_left : C.R ≤ C.R ⊔ Algebra.adjoin k (range a)) hf, 1, Subalgebra.one_mem _, by simp, by simp⟩

structure IsAdmissiblePoint (Y : PushedValuation X) (P : K →ₐ[k] Ω) : Prop where
  norm : ∀ f, ‖P f‖ = ‖pushedPoint Y f‖
  gauss : IsGaussTuple (normValuation Ω) P a 1

theorem isAdmissiblePoint_norm_of_mem_centerRing (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) {P : K →ₐ[k] Ω} (hP : IsAdmissiblePoint Y P) (f : K) (hf : (f : Ω) ∈ X.C₂.R) :
    ‖P f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P f‖ < 1) ∧ (‖(f : Ω)‖ = 1 → ‖P f‖ = 1) := by
  rw [hP.norm]
  have h := hF.1 (IntermediateField.inclusion le_sup_left f) (secondChart_centerRing_le_thirdChart X hf)
  refine ⟨h.1, h.2.1, fun h1 => ?_⟩
  have := h.2.2
  rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)

theorem isAdmissiblePoint_norm_monomialCoords (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) {P : K →ₐ[k] Ω} (hP : IsAdmissiblePoint Y P) (i : Fin X.C₂.r) (f : K)
    (hf : (f : Ω) = X.C₂.x i) : ‖P f‖ = ‖X.C₂.x i‖ := by
  rw [hP.norm]
  have hx3 : ∀ i, ‖pushedPoint Y ⟨X.C₃.x i, X.C₃.mem_of_mem_centerRing (X.C₃.x_mem i).1⟩‖ = ‖X.C₃.x i‖ := fun i =>
    hF.2.1 i _ rfl
  have e : f = ⟨X.C₂.x i, X.C₂.mem_of_mem_centerRing (X.C₂.x_mem i).1⟩ := Subtype.ext hf
  rw [e]
  exact norm_pushedPoint_of_isMonomial Y hF X.C₃ le_rfl hx3 _ ((X.h₃ true).le.2 i)

theorem exists_isCentredPoint_secondChart_extending (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω}
    (hP : IsAdmissiblePoint Y P) : ∃ π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π ∧
      (∀ (z : centerSubalgebraSupAdjoin X.C₂ a) (f : K), (z : Ω) = f → π z = P f) ∧ ∀ i (z : centerSubalgebraSupAdjoin X.C₂ a), (z : Ω) = a i → π z = a i := by
  obtain ⟨Pa, h1, h2⟩ := exists_extension_adjoinTuple_of_isGaussTuple P hga hP.gauss
  refine ⟨Pa.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X.C₂)),
    isCentredPoint_restrict_of_extension X.C₂ P (isAdmissiblePoint_norm_of_mem_centerRing Y hF hP) (isAdmissiblePoint_norm_monomialCoords Y hF hP) hga hP.gauss Pa h1 h2, fun z f hz => ?_, fun i z hz => ?_⟩
  · rw [← h1 f]
    show Pa (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X.C₂) z) = Pa (IntermediateField.inclusion le_sup_left f)
    exact congrArg Pa (Subtype.ext hz)
  · rw [← h2 i]
    show Pa (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X.C₂) z) = Pa ⟨a i, apply_mem_sup_adjoin_range K a i⟩
    exact congrArg Pa (Subtype.ext hz)

theorem isCentredPoint_val_secondChart (hga : IsGaussTuple (normValuation Ω) K.val a 1) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := by
  have h := isCentredPoint_restrict_of_extension X.C₂ K.val (fun f hf => by
      have h0 : ‖((f : K) : Ω)‖₊ ≤ 1 := X.C₂.valuation_le_one hf
      refine ⟨by exact_mod_cast h0, id, id⟩) (fun i f hf => by simp [hf])
    hga hga (adjoinTuple K a).val (fun _ => rfl) (fun _ => rfl)
  exact h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
