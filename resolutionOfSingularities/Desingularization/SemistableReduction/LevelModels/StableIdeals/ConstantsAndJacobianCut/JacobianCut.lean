import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.ConstantsLogCoordinates
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FunctionFieldForm
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrumAxioms
import Desingularization.SemistableReduction.SncBlowups.StableSncModelDefs
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LogChartAlgebra.SubalgebraSpectrum
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupComposition
import Desingularization.SemistableReduction.LogChartAlgebra.UnitFace
import Desingularization.SemistableReduction.LogChartAlgebra.FaceGeneralization
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordinatesOfTaylorMap
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartTranscendenceDegree
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedExtension
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapExistsUnique
import Desingularization.SemistableReduction.LogChartAlgebra.ClosureExtension
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionProperties
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormula
import Desingularization.SemistableReduction.LogChartAlgebra.DimensionFormulaAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialUnitExponentZero
import Desingularization.SemistableReduction.LogChartAlgebra.FaceComplementPrime
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartNearPoint
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOverMonomialSubalgebra
import Desingularization.SemistableReduction.LogChartAlgebra.SeparatingTranscendenceBasis
import Desingularization.SemistableReduction.LogChartAlgebra.GradingProperties
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosure
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureInvariance
import Desingularization.SemistableReduction.LogChartAlgebra.CoherentIdeals
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartMaximalIdealSpan
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartResidueFieldSeparable
import Desingularization.SemistableReduction.LogChartAlgebra.JacobianCoordinates
import Desingularization.SemistableReduction.LogChartAlgebra.KrullDomain
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupPointReparametrization
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialDivisorUnitTimesMonomial
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorStableIdealMonomial
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMonomialDivisor
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupModels
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidMonomials
import Desingularization.SemistableReduction.LogChartAlgebra.NormalIntersectionHeightOne
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChartDescription
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationFinite
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizationInvariant
import Desingularization.SemistableReduction.LogChartAlgebra.SaturatedMonoidAlgebraNormal
import Desingularization.SemistableReduction.LogChartAlgebra.SeminormPoints
import Desingularization.SemistableReduction.LogChartAlgebra.StrictNormalCrossingsIffMonoidFree
import Desingularization.SemistableReduction.LogChartAlgebra.NoFreeParametersOnStratum
import Desingularization.CommutativeAlgebra.NonzeroBoxPoint
import Desingularization.CommutativeAlgebra.StarSubdivisionIndex
import Desingularization.SemistableReduction.LogChartAlgebra.MinimalNonSimplicialSubdivision
import Desingularization.SemistableReduction.LogChartAlgebra.MultiplicityLowering
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionGlobal
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapAtPoint
import Desingularization.SemistableReduction.LogChartAlgebra.EtaleOfFormallyUnramified
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeCriterion
import Desingularization.SemistableReduction.LogChartAlgebra.NormalVariety
import Desingularization.SemistableReduction.SeriesFamilies.GaussNormProperties
import Desingularization.SemistableReduction.SeriesFamilies.CoeffPreservation
import Desingularization.SemistableReduction.SeriesFamilies.CoeffSpan
import Desingularization.SemistableReduction.SeriesFamilies.DeformationExtension
import Desingularization.SemistableReduction.SncBlowups.BlowupIdentification
import Desingularization.SemistableReduction.SncBlowups.ChartBlowupSnc
import Desingularization.SemistableReduction.SncBlowups.ConsequencesOfCut
import Desingularization.SemistableReduction.SncBlowups.ConormalGeneratorOfDeltaPrincipal
import Desingularization.SemistableReduction.SncBlowups.ChartBlowupGeneratesClosureIdeal
import Desingularization.SemistableReduction.SncBlowups.NormalizedBlowupChart
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesOfNormal
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesFromResidue
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordinatesNormal
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.NormalizationIntegrality
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.GlobalPresentations.StablePresentations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.BareResidueField
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.SpectralValuationOnAlgClosure
import Desingularization.SemistableReduction.LevelModels.CompleteValuedGrounds.AdicCompletionValuedField
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.ExtendedValuation
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.GaussLemmaPowerSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.AffineChartsAndValuations
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.GradedCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.VarietyProperties
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
import Desingularization.SemistableReduction.SncBlowups.GaussPointPrincipalizationDefs
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.PresentationChains.ChartFamily
import Desingularization.SemistableReduction.GlobalPresentations.LogBlowupsAndTaylorIdeals
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.SemistableReduction.LocalDominatingModels.BallFamilies
import Desingularization.SemistableReduction.SeriesFamilies.CarrierDefs
import Desingularization.SemistableReduction.LogChartAlgebra.LogCharts
import Desingularization.SemistableReduction.Patching.SncChartsAndGluing
import Desingularization.SemistableReduction.Patching.LogBlowupHypotheses
import Desingularization.SemistableReduction.LocalDominatingModels.LogBlowupPoints
import Desingularization.SemistableReduction.LevelModels.ChartPresentations.UniformizerFrames.UniformizerFrame
import Desingularization.SemistableReduction.LocalDominatingModels.LocalDominatingModels
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizedFrames
import Desingularization.CubePatching.PointwiseToGerm
import Desingularization.SemistableReduction.ProjectiveResolution.ProjectiveResolutionPrimeChar
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.LevelSemistableReduction
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogBlowupsAndTaylorMaps
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartProperties
import Desingularization.SemistableReduction.SeriesFamilies.Properties
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorMapUniqueness
import Desingularization.SemistableReduction.LogChartAlgebra.GaussNormValuationBound
import Desingularization.SemistableReduction.LogChartAlgebra.MonomialIdealBoundsTaylor
import Desingularization.SemistableReduction.LogChartAlgebra.LogBlowupLocalProperties
import Desingularization.SemistableReduction.LogChartAlgebra.LogCoordReparametrization
import Desingularization.SemistableReduction.LogChartAlgebra.IntegralClosureAndIdealSheaves
import Desingularization.SemistableReduction.LogChartAlgebra.OpennessOfSncLocus
import Desingularization.SemistableReduction.LogChartAlgebra.TaylorCoeffIdealMonomial
import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentations
import Desingularization.SemistableReduction.SeriesFamilies.GenericTranslateDescent
import Desingularization.SemistableReduction.GoodOpenLoci.GoodOpenTorus
import Desingularization.SemistableReduction.GoodOpenLoci.TaylorCoeffMonomial
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
import Desingularization.SemistableReduction.SncBlowups.StarredIdeal
import Desingularization.SemistableReduction.LogChartAlgebra.TrivialLogBlowup
import Desingularization.SemistableReduction.LogChartAlgebra.BlowupCompositionStability
import Desingularization.SemistableReduction.LogChartAlgebra.BlowupStabilityCriterion
import Desingularization.SemistableReduction.LogChartAlgebra.MulPowIdealSpan
import Desingularization.SemistableReduction.Patching.NormalizedBlowupCenter
import Desingularization.SemistableReduction.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.SeriesFamilies.TorusPresentationChains
import Desingularization.SemistableReduction.SeriesFamilies.PresentationsAt
import Desingularization.SemistableReduction.SeriesFamilies.PresentationChains
import Desingularization.SemistableReduction.SeriesFamilies.PresentationWords
import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpan
import Desingularization.SemistableReduction.SeriesFamilies.StableNormalizedBlowup
import Desingularization.SemistableReduction.SeriesFamilies.StrictlyStableIdealExtension
import Desingularization.SemistableReduction.GlobalPresentations.StableRefinement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrPointsAndTubeTopology
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparation
import Desingularization.SemistableReduction.SeriesFamilies.EquivariantChainLift
import Desingularization.SemistableReduction.SeriesFamilies.PresentationFamilyLift
import Desingularization.SemistableReduction.SeriesFamilies.RadicalSpanMonotonicity
import Desingularization.SemistableReduction.SeriesFamilies.MonomialIdealStability
import Desingularization.SemistableReduction.SeriesFamilies.SpanInBasic
import Desingularization.SemistableReduction.SeriesFamilies.IdealOperationStability
import Desingularization.SemistableReduction.SeriesFamilies.IntegralClosureCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.BlowupChainLift
import Desingularization.SemistableReduction.SeriesFamilies.RestrictedFrame
import Desingularization.SemistableReduction.SeriesFamilies.InvariantChartRestriction
import Desingularization.SemistableReduction.SeriesFamilies.ResidueImageGenerators
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealPrincipal
import Desingularization.SemistableReduction.SeriesFamilies.RestrictIdealBoundary
import Desingularization.SemistableReduction.SeriesFamilies.StableIdealSheaf
import Desingularization.SemistableReduction.SeriesFamilies.StrictStability
import Desingularization.SemistableReduction.SeriesFamilies.StrictStabilityMembership
import Desingularization.SemistableReduction.SeriesFamilies.IntegralClosureStability
import Desingularization.SemistableReduction.SeriesFamilies.MulIdealCoeffs
import Desingularization.SemistableReduction.SeriesFamilies.DominatesStability
import Desingularization.SemistableReduction.SeriesFamilies.InvariantPoint
import Desingularization.SemistableReduction.SncBlowups.InvariantOpenClosureStable
import Desingularization.SemistableReduction.SncBlowups.DominationOfNormalizedBlowup
import Desingularization.SemistableReduction.SncBlowups.DeltaIdealGeneratedByMinors
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealOfCutOutByBoundary
import Desingularization.SemistableReduction.SncBlowups.MulInvIdealMinorsCoeffs
import Desingularization.SemistableReduction.SncBlowups.CutStratumFrameDefs
import Desingularization.SemistableReduction.SncBlowups.LocalGenerationOfIntegralClosure
import Desingularization.SemistableReduction.SncBlowups.GluedStarIdeal
import Desingularization.SemistableReduction.SncBlowups.LocalPrincipalGeneration
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealProperties
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealLogTranslation
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealOperations
import Desingularization.SemistableReduction.SncBlowups.TaylorNormBounds
import Desingularization.SemistableReduction.Patching.NormalizedBlowupIntegrallyClosed
import Desingularization.SemistableReduction.Patching.MonomialBlowupStep
import Desingularization.SemistableReduction.Patching.BoundsSameQIdeals
import Desingularization.SemistableReduction.SncBlowups.StableIdealsRestrictPullBack
import Desingularization.SemistableReduction.SncBlowups.PresentationCoeffs
import Desingularization.SemistableReduction.SncBlowups.PreimageSubmodule
import Desingularization.SemistableReduction.SncBlowups.StableRestrictIdeal
import Desingularization.SemistableReduction.SncBlowups.StablePreimageIntegralClosure
import Desingularization.SemistableReduction.SncBlowups.RestrictionNearLocus
import Desingularization.SemistableReduction.SncBlowups.SncLogCoordOfProperIdeal
import Desingularization.SemistableReduction.SncBlowups.NonUnitsSpanInRange
import Desingularization.SemistableReduction.SncBlowups.StrictStability
import Desingularization.SemistableReduction.SncBlowups.StableIdealPresentations
import Desingularization.SemistableReduction.SncBlowups.PreservesCoefficients
import Desingularization.SemistableReduction.SncBlowups.StrictlyStableIdeals
import Desingularization.SemistableReduction.LocalDominatingModels.LocalizationProperties
import Desingularization.SemistableReduction.LocalDominatingModels.FrameTransport
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalDominatingModels.FamilyResults
import Desingularization.SemistableReduction.LocalDominatingModels.CentersAndRadicals
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algHom_algebraMap_of_hasConstants {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') (c : k) :
    ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := by
  have hint : ∀ c : k, vk c ≤ 1 → ρ ⟨algebraMap k K c, hk c⟩ = algebraMap k K' c := fun c hc =>
    ρ.commutes (⟨c, hc⟩ : vk.integer)
  by_cases hc : vk c ≤ 1
  · exact hint c hc
  · have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hci : vk c⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_le.1 hc).le
    have h1 : ρ ⟨algebraMap k K c, hk c⟩ * ρ ⟨algebraMap k K c⁻¹, hk c⁻¹⟩ = 1 := by
      rw [← map_mul, ← map_one ρ]
      exact congrArg ρ (Subtype.ext (by
        show algebraMap k K c * algebraMap k K c⁻¹ = 1
        rw [← map_mul, mul_inv_cancel₀ hc0, map_one]))
    rw [hint _ hci, map_inv₀] at h1
    exact eq_of_mul_inv_eq_one h1

noncomputable def residueMapOverConstants {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) (ρ : ξ →ₐ[vk.integer] K') : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hk →ₐ[k] K' where
  toFun x := ρ ⟨x.1, x.2⟩
  map_one' := map_one ρ
  map_mul' x y := map_mul ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  map_zero' := map_zero ρ
  map_add' x y := map_add ρ ⟨x.1, x.2⟩ ⟨y.1, y.2⟩
  commutes' c := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.algHom_algebraMap_of_hasConstants hk ρ c

theorem isResidueMap_toFieldSubalgebra {ξ : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants ξ) {ρ : ξ →ₐ[vk.integer] K'} (hρ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsResidueMap ξ ρ) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsResidueMap (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hk) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.residueMapOverConstants hk ρ) :=
  ⟨fun z => by obtain ⟨x, hx⟩ := hρ.1 z; exact ⟨⟨x.1, x.2⟩, hx⟩, fun f => hρ.2 ⟨f.1, f.2⟩⟩

theorem isEssentialPoint_toFieldSubalgebra (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {R : Subalgebra vk.integer K} (hk : Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ContainsConstants R) (h : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsEssentiallyFiniteType R) :
    Desingularization.SemistableReduction.SingularLocusIdeals.IsEssentiallyFiniteType (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants R hk) := by
  obtain ⟨A, ⟨t, ht⟩, hfrac, hRA⟩ := h
  obtain ⟨hloc, hAR, hfr⟩ := hBo.spec_iff.1 hRA
  have hsub : ∀ a ∈ A, a ∈ Algebra.adjoin k (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin hx
    | algebraMap r => exact (Algebra.adjoin k (t : Set K)).algebraMap_mem (r : k)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  refine ⟨Algebra.adjoin k (t : Set K), ⟨t, rfl⟩, fun x => ?_, hBa.spec_iff.2 ⟨hloc, ?_, fun x hx => ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac x
    exact ⟨a, hsub a ha, b, hsub b hb, hb0, rfl⟩
  · refine Algebra.adjoin_le fun x hx => hAR ?_
    rw [← ht]; exact Algebra.subset_adjoin hx
  · obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfr x hx
    exact ⟨a, hsub a ha, b, hsub b hb, hbU, rfl⟩
end

theorem jacobianCut_of_field {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] (hBo : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk)
    (hBa : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) (hJ : Desingularization.SemistableReduction.SingularLocusIdeals.JacobianCriterionIffCut k) : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.JacobianCriterionOffBoundary vk := by
  intro K K' _ _ _ _ π ξ R ρ c hess hξR hρ h1 hgood htr
  obtain ⟨C₀⟩ := hgood
  obtain ⟨hk, hm₀, hr₀⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C₀ h1
  obtain ⟨ϖ, hϖ0, hϖlt, -⟩ := C₀.bdry
  obtain ⟨hξl, hRξ, hξfr⟩ := hBo.spec_iff.1 hξR
  have hkξ := hk.mono hRξ
  have key := hJ (fun _ => π R) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants ξ hkξ) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toSubalgebraOfConstants R hk) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.residueMapOverConstants hkξ ρ) c (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.isEssentialPoint_toFieldSubalgebra hBo hBa hk hess)
    (hBa.spec_iff.2 ⟨hξl, hRξ, hξfr⟩) (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.isResidueMap_toFieldSubalgebra hkξ hρ) h1 ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C₀ hk hm₀ hr₀ h1⟩ htr
  refine Iff.trans (Iff.trans Iff.rfl key) ⟨?_, ?_⟩
  · rintro ⟨C', b, -, hr, hcl⟩
    have : IsEmpty (Fin C'.r) := by rw [hr]; infer_instance
    have : IsEmpty (Fin (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ofConstantsLogCoord hk C' hr h1 hϖ0 hϖlt).r) := (inferInstance : IsEmpty (Fin 0))
    refine ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.ofConstantsLogCoord hk C' hr h1 hϖ0 hϖlt, b, Or.inl rfl, rfl, ?_⟩
    rw [Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.closureIdeal_toFieldSubalgebra, Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.spanIn_toFieldSubalgebra] at hcl
    rw [hcl]
    congr 2
    rw [Set.range_eq_empty, Set.range_eq_empty]
  · rintro ⟨C, b, -, hr, hcl⟩
    obtain ⟨-, hm, -⟩ := Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.hasConstants_and_ranks_eq_zero_of_one_mem C h1
    have : IsEmpty (Fin C.r) := by rw [hr]; infer_instance
    have : IsEmpty (Fin (Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1).r) := (inferInstance : IsEmpty (Fin 0))
    refine ⟨Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.toConstantsLogCoord C hk hm hr h1, b, fun a => ⟨fun _ i => i.elim0, fun _ => AddSubmonoid.mem_bot.2 (Subsingleton.elim _ _)⟩, rfl, ?_⟩
    rw [Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.closureIdeal_toFieldSubalgebra, Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra.spanIn_toFieldSubalgebra, hcl]
    congr 2
    rw [Set.range_eq_empty, Set.range_eq_empty]

end Desingularization.SemistableReduction.LevelSubrings.ConstantsSubalgebra
