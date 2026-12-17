import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IndexDivisorCharP
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.IteratedTaylorSeriesBounds
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TotalDegreeCoeffBound
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldGroundMargin
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.SeparableDenseGenerator
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueSubfieldOfValuation
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ClosureUnitBall
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LeadingMonomials
import Desingularization.LogResolution.FFiniteResolution.PBasis.NormalizedGroundChange
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ResidueTranscendenceDegree
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.TwistedDerivations
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.OrthogonalPBasis
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.LaurentMonomials
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialChartUniformization
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdjoinModel
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.AdicCompletionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.MonomialFractionClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.AlgClosedIsometricEmbedding
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.ValuationClosure
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.DerivationBounds
import Desingularization.LogResolution.ThickLocalUniformization.SpectralValuationCompletion
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

variable (p : ℕ) [Fact p.Prime]

theorem sliceTheorem_of_isometricEmbedding_of_inseparableRootFree
    (hOver : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → IteratedTaylorSeriesBoundedAtLargerRadius p Ω w)
    (hCoef : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w)
    (hAmb : ExistsIsometricEmbeddingIntoCompleteAlgClosed.{u} p) (hA4 : InseparableRootFreeAndDerivBound.{u} p) : GroundFieldChange.SliceTheorem.{u} p :=
  sliceTheorem_of_existsAlmostIterativeModelWithGroundMargin (forall_existsStableConvergentModel_of_forall_bounded (p := p) hOver)
    (fun Ω _ _ _ w _ => existsBoundedDualDerivations_of_existsOrthogonalPBasis (p := p) (Ω := Ω) (w := w)
      (OrthogonalPBasis.existsOrthogonalPBasis_of_existsCompleteAlgClosedIsometricExtension p hAmb hA4))
    (existsIndexDivisorCharP p) hCoef (fun Ω _ _ _ w _ => rankResidueTrdegOfApproximation Ω w)

theorem existsIsometricEmbeddingIntoCompleteAlgClosed : ExistsIsometricEmbeddingIntoCompleteAlgClosed.{u} p := fun H _ _ v => Desingularization.LogResolution.ThickLocalUniformization.exists_isCompleteValuation_isAlgClosed_extension p H v

theorem sliceTheorem_of_inseparableRootFreeAndDerivBound
    (hOver : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → IteratedTaylorSeriesBoundedAtLargerRadius p Ω w)
    (hCoef : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w)
    (hA4 : InseparableRootFreeAndDerivBound.{u} p) : GroundFieldChange.SliceTheorem.{u} p :=
  sliceTheorem_of_isometricEmbedding_of_inseparableRootFree p hOver hCoef (existsIsometricEmbeddingIntoCompleteAlgClosed p) hA4

theorem sliceTheorem_of_iteratedTaylorSeriesBounded
    (hOver : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → IteratedTaylorSeriesBoundedAtLargerRadius p Ω w)
    (hCoef : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w) : GroundFieldChange.SliceTheorem.{u} p :=
  sliceTheorem_of_inseparableRootFreeAndDerivBound p hOver hCoef (inseparableRootFreeAndDerivBound p)

theorem sliceTheorem_of_existsCoefficientFieldOfGroundMargin
    (hCoef : ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0),
      ThickLocalUniformization.IsCompleteValuation w → ExistsCoefficientFieldOfGroundMargin p Ω w) : GroundFieldChange.SliceTheorem.{u} p :=
  sliceTheorem_of_iteratedTaylorSeriesBounded p (fun Ω _ _ _ w _ => iteratedTaylorSeriesBoundedAtLargerRadius (p := p) (Ω := Ω) (w := w)) hCoef

theorem sliceTheorem : GroundFieldChange.SliceTheorem.{u} p := sliceTheorem_of_existsCoefficientFieldOfGroundMargin p (forall_existsCoefficientFieldOfGroundMargin p)

theorem localUniformizationOfCorankZero_of_thickGroundChangeSetting (h1 : ExistsThickGroundChangeSettingOfCorankZero.{u} p) (hC : GroundFieldChange.MonomialChartUniformizationDescendsOfThickGroundChange.{u} p) :
    ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationOfCorankZero p Ω w :=
  localUniformizationOfCorankZero_of_thickGroundChange p h1 abhyankarExtensionLocalUniformization hC

theorem localUniformizationOfCorankZero_of_separableDenseGenerator (hNA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.ExistsSeparableDenseGenerator.{u} p) (hC : GroundFieldChange.MonomialChartUniformizationDescendsOfThickGroundChange.{u} p) :
    ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationOfCorankZero p Ω w :=
  localUniformizationOfCorankZero_of_thickGroundChangeSetting p
    (existsThickGroundChangeSetting_of_separableDenseGenerator p (thick_of_corankZero p) (valueGroup_free_of_ratRank p) (existsCoefficientFieldOfCorankZero p) hNA
      (immediateSeparableSubsetClosure p)) hC

theorem localUniformizationOfCorankZero_of_monomialChartDescends (hC : GroundFieldChange.MonomialChartUniformizationDescendsOfThickGroundChange.{u} p) :
    ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationOfCorankZero p Ω w :=
  localUniformizationOfCorankZero_of_separableDenseGenerator p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.existsSeparableDenseGenerator p) hC

theorem localUniformizationOfCorankZero : ThickLocalUniformization.ForAllCompleteAlgClosed.{u} p fun Ω _ _ w => ThickLocalUniformization.LocalUniformizationOfCorankZero p Ω w :=
  localUniformizationOfCorankZero_of_monomialChartDescends p (Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.SeparableDenseModel.monomialChartUniformization_descends_of_thickGroundChange p)

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
