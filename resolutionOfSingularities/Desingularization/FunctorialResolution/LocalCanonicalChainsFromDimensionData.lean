import Desingularization.FunctorialResolution.ChartChainConditions
import Desingularization.FunctorialResolution.GenericBasePoints.BaseAtGenericPoint
import Desingularization.FunctorialResolution.ChainConditionsFromPrincipalPieces
import Desingularization.FunctorialResolution.InvertibilityFromPieces
import Desingularization.FunctorialResolution.ArcsOnCharts.JetCovers
import Desingularization.FunctorialResolution.ChainConstruction.GoodChainConditions
import Desingularization.CommutativeAlgebra.FarkasWeyl
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductionsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartsSupplement
import Desingularization.SemistableReduction.ChartsOfValuations.RankTrdegHenselizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.IntegrallyClosedStalkSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationFiniteSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizationMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizedBlowupNormalizationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ProjectiveModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SectionsSubalgebraChartSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.SpecSubalgebraMorphismSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraFractionFieldSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraLocalRingSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.StalkSubalgebraSpecializationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.ValuativeSeparatednessSupplement
import Desingularization.SemistableReduction.LocalDominatingModels.NormCalculus
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.OrthonormalFrames.FramedDatumSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LogChartsAndTaylorMapsSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution

open AlgebraicGeometry Desingularization.Functorial Desingularization.FunctorialResolution Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.JetTubes

noncomputable section

attribute [local instance] globalSectionsAlgebra

def DimensionDataExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (j : ℕ) (R : FunctorialBlowupTower k j)
    (W : Desingularization.Functorial.Variety k) (w : W.scheme) (G : TowerSetup R W w),
    ∃ (s : Finset ℕ) (e : ℕ → FractionRing Γ(W.scheme, ⊤)), Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k G.reesData s e

theorem chainConditions_of_parts (ha : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (hb : ChartChainRegularOfCenter.{u}) (hd : DimensionDataExists.{u}) : RegularChartChainExists.{u} := by
  intro k _ _ _ p _ _ j R W w G hρ F ι Λ _ _ Ach ci cj hh J k₀ d hArcs hJet
  haveI : IsDomain (powerSubalgebra k G.reesData.baseIdeal G.frobeniusPower) := G.isDomain_powerSubring
  obtain ⟨hft, hred, mc, cc, hspan, hnzd, hreg⟩ := hb k p j R W w G
  obtain ⟨s, e, hdim⟩ := hd k p j R W w G
  obtain ⟨mn, nnG, mJ, JG, hcen, hthird, hregS, -, hgen, hnorm, hclosed⟩ :=
    ha k p Γ(W.scheme, ⊤) (FractionRing Γ(W.scheme, ⊤)) hft hred _ _ G.reesData G.frobeniusPower
      G.jetOrder G.jetSetup G.jetTube hρ F ι Λ Ach ci cj hh J k₀ d s e G.isRees hdim hArcs hJet
      mc cc hspan hnzd
  obtain ⟨hR, hfirst⟩ := hreg mn nnG mJ JG hcen hregS
  exact ⟨⟨mc, cc, mn, nnG, mJ, JG⟩, hR, hfirst, hthird, hgen, hnorm, hclosed⟩

theorem localCanonicalChain_of_chainExistence_dimension (hch : SingularIdealPrincipalOnCharts.{u}) (hSOB : TowerSetupOverBase.{u}) (hY : FullTubeOfPrincipalCharts.{u}) (hFF : ArcsLiftToCharts.{u})
    (h3a : Desingularization.FunctorialResolution.ChainConstruction.ExistsGoodChain.{u}) (h3b : ChartChainRegularOfCenter.{u}) (hd : DimensionDataExists.{u}) (h6b : ChartChainCanonicalOfInvariantCover.{u})
    (hISj : Desingularization.FunctorialResolution.Ingredients.SingularLocusIdealSmoothStable.{u}) (hY3 : Desingularization.FunctorialResolution.FormalTubes.TubeChartIdealOfLift.{u}) : Desingularization.FunctorialResolution.ProofSteps.LocalCanonicalChainsOfIngredients.{u} := by
  exact chains_from_ingredients_of_steps hch (fun _ => GenericBasePoints.exists_base_at_generic_point) (fun _ => hSOB)
    (fun _ => hY) jet_cover_exists (fun _ => hFF) (fun _ => chainConditions_of_parts h3a h3b hd)
    (fun _ => chartChainCanonicalOfCover_of_steps invertible_of_pieces h6b) chain_conditions_of_principal_pieces hISj hY3

end

end Desingularization.FunctorialResolution
