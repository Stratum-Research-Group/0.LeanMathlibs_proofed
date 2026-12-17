import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.StabilityCriteria
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IntegralFractions
import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartDescentOfMonomials
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartsOfAffineModels
import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PointsNearCoordinates
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsChartDescent_and_properties_of_isNormSurjective [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ho : IsNormSurjective Ω) :
    HenselizationClosureProperties k Ω ∧ HenselizationPointExtension k Ω ∧ PresentedFunctionMemHenselization k Ω ∧ PointsLiftAlongToricRefinement k Ω ∧ HenselizationEventuallyInChart k Ω ∧ ToricMonomializationOnBall k Ω ∧ ExistsStableToricRefinementOfBounds k Ω ∧ ExistsToricRefinementStableAt k Ω ∧
      StabilityCriteria k Ω ∧ ExistsChartDescent k Ω := by
  have hT : ExistsToricRefinement k Ω (normValuation Ω) := existsToricRefinement_of_charP p hk
  have hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω) := chartGroundedOfDenOverOrLE_of_charP p hk
  exact ⟨henselizationClosureProperties p, henselizationPointExtension_of_charP p hk, presentedFunctionMemHenselization p, pointsLiftAlongToricRefinement_of_uniformlyClose p hD uniformlyClose_of_groundClose,
    henselizationEventuallyInChart p hk (localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk hD), toricMonomializationOnBall p hk ho hT,
    existsStableToricRefinementOfBounds p hk ho hT hD (existsChartAdjoinGaussUnits p hk),
    existsToricRefinementStableAt p hk ho hT hD, stabilityCriteria_of_chartGroundedOfDenOverOrLE p hk hD, existsChartDescent_of_monomialProperties p hk (monomialProperties_of_charP p hk)⟩

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
