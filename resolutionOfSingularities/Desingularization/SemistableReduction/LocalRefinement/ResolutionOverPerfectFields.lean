import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristic
import Desingularization.SemistableReduction.LocalRefinement.DimensionBounds.KrullDimensionOfProjectiveVarieties
import Desingularization.ResolutionOverPerfectFields
import Desingularization.SemistableReduction.StableCharts.StableChartsInAllAmbients
import Desingularization.SemistableReduction.SchemeModels.LogResolutionProperties
import Desingularization.StatementDefinitionsSupplement
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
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
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointSeparationSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.LocalRefinementOfStableChartsSupplement
import Desingularization.SemistableReduction.PositiveCharacteristicResolution.ResolutionInPositiveCharacteristicSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.SemistableReduction.LocalRefinement

attribute [local instance] MvPolynomial.gradedAlgebra

theorem strongProjectiveResolutionOfValuedFunctionFields : Desingularization.SemistableReduction.StrongProjectiveResolutionOfValuedFunctionFields.{u} := by
  refine strongProjectiveResolutionOfValuedFunctionFields_of_localRefinement ?_ ?_
  · intro k _ _ p _ _ n _
    exact ResolutionTheorems.localRefinementUpToDim
      Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p n
  · intro k _ _
    exact Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k

theorem embeddedLocalUniformizationImpliesResolution : Desingularization.EmbeddedLocalUniformizationImpliesResolution.{u} := by
  intro k _ _ p _ _ n _
  exact strongProjectiveResolutionOfValuedFunctionFields k p n
    (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)

theorem strongProjectiveResolutionOfPrimeChar : Desingularization.SemistableReduction.StrongProjectiveResolutionOfPrimeChar.{u} := by
  intro k _ _ p _ _ n
  exact strongProjectiveResolutionOfValuedFunctionFields k p n
    (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)

theorem resolutionInPositiveCharacteristic : Desingularization.ResolutionInPositiveCharacteristic.{u} := by
  intro k _ _ p _ _ n X hX hdim
  obtain ⟨W, π, U, hres, -⟩ := strongProjectiveResolutionOfPrimeChar k p n X hX hdim
  exact ⟨W, π, U, hres⟩

theorem forall_logResolutionIsoOverRegularLocus : Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.SchemeModels.LogResolutionIsoOverRegularLocus k n := by
  intro k _ _ p _ _ n
  have hLoc : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
      Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n →
        Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n := by
    intro k _ _ p _ _ n _
    exact ResolutionTheorems.localRefinementUpToDim
      Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p n
  exact monomialUniformization_and_sncResolution_of_localRefinement hLoc
    (fun k _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k)
    k p n (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)

theorem forall_logResolutionOfSeparatedFiniteTypeSchemes : Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.SemistableReduction.SchemeModels.LogResolutionOfSeparatedFiniteTypeSchemes k n := by
  intro k _ _ p _ _ n
  have hLoc : ∀ (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ),
      Desingularization.SemistableReduction.HasMonomialChartUniformizationOfTrdegLE k n →
        Desingularization.SemistableReduction.Cubes.LocalRefinementUpToDim k n := by
    intro k _ _ p _ _ n _
    exact ResolutionTheorems.localRefinementUpToDim
      Desingularization.SemistableReduction.FormalFlows.existsStableChartAdaptedToAxesInAllAmbients k p n
  exact monomialUniformization_and_separatedResolution_of_localRefinement hLoc
    (fun k _ _ => Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra.ChartProperties.toricResolution k)
    k p n (Desingularization.SemistableReduction.strong_embedded_local_uniformization k p n)

theorem forall_resolutionOfSeparatedFiniteTypeSchemes : Desingularization.SemistableReduction.ForallFieldOfPrimeChar.{u} fun k _ _ n => Desingularization.ResolutionOfSeparatedFiniteTypeSchemes k n := by
  intro k _ _ p _ _ n X f hX hsep hlft hqc hdim
  obtain ⟨W, π, U, hres, hreg, -⟩ :=
    forall_logResolutionOfSeparatedFiniteTypeSchemes k p n X f hX hsep hlft hqc hdim
  exact ⟨W, π, U, hres, hreg⟩

theorem exists_resolution (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  exact resolution_of_separated_finiteType_of_forall_charP forall_resolutionOfSeparatedFiniteTypeSchemes k p X f

theorem exists_resolution_of_projective (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (X : Scheme.{u}) [IsIntegral X] (N : ℕ)
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) k)) [IsClosedImmersion i] :
    ∃ (W : Scheme.{u}) (π : W ⟶ X) (U : X.Opens),
      IsIntegral W ∧ (∀ w : W, IsRegularLocalRing (W.presheaf.stalk w)) ∧ IsProper π ∧
      (U : Set X).Nonempty ∧ IsIso (π ∣_ U) ∧ ∀ x : X, x ∈ U ↔ IsRegularLocalRing (X.presheaf.stalk x) := by
  exact resolution_of_projective_of_strongProjectiveResolution strongProjectiveResolutionOfPrimeChar k p X N i

end Desingularization.SemistableReduction.LocalRefinement

theorem Desingularization.resolutionOverInfinitePerfectField : _root_.Desingularization.ResolutionOverInfinitePerfectField.{u} := by
  intro k _ _ _ p _ _ X f _ _ _ _
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  exact Desingularization.SemistableReduction.LocalRefinement.exists_resolution k p X f

theorem Desingularization.resolutionOverPerfectField : _root_.Desingularization.ResolutionOverPerfectField.{u} := by
  intro k _ _ p _ _ X f _ _ _ _
  haveI : Desingularization.PerfectBaseField k := Desingularization.PerfectBaseField.of_perfectField k
  exact Desingularization.SemistableReduction.LocalRefinement.exists_resolution k p X f
