import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.GroundChartTheorem
import Desingularization.SemistableReduction.ResidueCharP.AmbientFields.CorankInductionReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LocalUniformizationTorusInvariant
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases

theorem existsChartAfterGaussExtension_of_chartStable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω] (n : ℕ)
    (hEmb : EmbedsValuedFunctionFields vk Ω) (hBig : IsLargeExtension k Ω) (hT : ExistsChartStableWithDistinguishedCoordinate vk Ω)
    (h5 : ∀ K₀ : IntermediateField k Ω, Algebra.EssFiniteType k K₀ → Desingularization.SemistableReduction.LevelSubrings.ImagesHaveExtensionProperty K₀) (hRF : Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG vk)
    (hWeightedBoundProperties : WeightedBoundProperties vk) (hGaussExtension : GaussExtensionProperties vk) (hRS : SemistableChartLogCoordinates vk) (hAW : SeparableAlgebraicityOfWords vk) (hTorusFamily : VariableTorusIsFamily vk) (hML : NormBoundOfNonunitsAtLocalization vk)
    (hKr : KrullDomainProperty vk) (hLevEx : ExistsFieldOfDefinition vk) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial k Ω (normValuation Ω)) : ExistsChartAfterGaussExtension vk n :=
  Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.existsChartAfterGaussExtension_of_chartStable vk n hEmb hBig hDiv hT h5 hLevEx (pointWithTopRingIsValuation vk) (intermediateFieldEssFiniteType (k := k)) (existsChartOfEmbeddedChart_of_normalizationIsFG vk hRF)
    (embeddedChartCorrespondence vk) (chartPropertyPassesToGaussExtension k (vk := vk)) (torusInvariantIsGaussAlongCharacters_of_gaussExtension vk hGaussExtension hWeightedBoundProperties) (setupProperties_of_normBoundOfNonunitsAtLocalization k hML)
    (chartsFullOfBallInvariantValuation vk) (familyRepresentedByIsometricAutomorphism_of_existsIsometricEvaluation vk (existsIsometricEvaluation_of_weightedBoundProperties vk hWeightedBoundProperties))
    (representingAutomorphismPreservesHenselization_of_existsIsometricEvaluation vk (existsIsometricEvaluation_of_weightedBoundProperties vk hWeightedBoundProperties) (inverseRepresentsInverseDeformation k)) (groupLawPassesToRepresentingAutomorphism_of_existsIsometricEvaluation vk (existsIsometricEvaluation_of_weightedBoundProperties vk hWeightedBoundProperties))
    (representingAutomorphismPreservesTori_of_existsIsometricEvaluation vk (existsIsometricEvaluation_of_weightedBoundProperties vk hWeightedBoundProperties))
    (stableChartPreservesFamily k (existsIsometricEvaluation_of_weightedBoundProperties vk hWeightedBoundProperties) (embeddedChartCorrespondence vk) hRS hML hKr) (isometricEmbeddingExtendsToGaussExtension vk) (familyExtendsToGaussExtension_of_gaussExtensionProperties vk hGaussExtension hAW hML)
    hTorusFamily (representsExtendedFamily_of_gaussExtensionProperties vk hGaussExtension) (existsCoordinateShiftOfRegularDirection vk) (coordinateShiftExtendsToGaussExtension vk)

theorem groundChartTheoremFromAmbient_of_divisors {kk : Type u} [Field kk] (g : RankOneBase kk) (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] [Algebra g.Eb Ω] (p : ℕ)
    (hLev : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsFieldOfDefinition g.vE) (hDiv : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.DivisorOfMonomialIsMonomial g.Eb Ω (normValuation Ω)) : GroundChartTheoremFromAmbient kk g Ω p := by
  intro hO hEm hT hEL rft hWeightedBoundProperties hGaussExtension hRS hAW hTorusFamily hMonomialKrull n
  have := hO.algc
  have hB : IsLargeExtension g.Eb Ω := isLargeExtension_of_isAmbientField g.ground Ω hO
  exact @existsChartAfterGaussExtension_of_chartStable _ _ g.vE _ _ Ω _ _ _ _ n hEm hB hT hEL rft hWeightedBoundProperties hGaussExtension hRS hAW hTorusFamily hMonomialKrull.mbd hMonomialKrull.krull hLev hDiv

end Desingularization.SemistableReduction.LevelIdeals
