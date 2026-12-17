import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChart
import Desingularization.SemistableReduction.ChartsOfValuations.ProductChartCofinality
import Desingularization.SemistableReduction.ChartsOfValuations.GaussExtensionMonomialization
import Desingularization.SemistableReduction.ChartsOfValuations.PointCoordinatesUniqueness
import Desingularization.SemistableReduction.ChartsOfValuations.ChartLipschitzNearness
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.TrivialOnBase
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {Ω : Type u} [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
  {w : Valuation Ω ℝ≥0}

theorem existsProductChartSeeingMonomials_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsProductChartSeeingMonomials k Ω w :=
  existsProductChartSeeingMonomials_of_gaussExtension hw (ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw) (gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) perronMultiplicative (chartExtendsSameResidueField_of_isTrivialOnBase hw) (chartExtendsTranscendentalResidue_of_isTrivialOnBase hw)

theorem productChartsCofinal_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ProductChartsCofinal k Ω w :=
  productChartsCofinal_of_existsProductChart hw (existsProductChartSeeingMonomials_of_isTrivialOnBase hw)

theorem expNegEpsLEOfProductChart_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExpNegEpsLEOfProductChart k Ω w :=
  expNegEpsLEOfProductChart_of_productChartsCofinal hw (dualDerivationsExistUnique_of_isTrivialOnBase hw) (logJacobianExistsUniqueMul_of_isTrivialOnBase hw) (productChartsCofinal_of_isTrivialOnBase hw)

theorem localMonomializationGaussExtension_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LocalMonomializationGaussExtension k Ω w :=
  localMonomializationGaussExtension_of_productChartsCofinal hw (productChartsCofinal_of_isTrivialOnBase hw) (expNegEpsLEOfProductChart_of_isTrivialOnBase hw) (existsProductChartSeeingMonomials_of_isTrivialOnBase hw)

theorem existsUniquePointOfCoordinates_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExistsUniquePointOfCoordinates k Ω w :=
  existsUniquePointOfCoordinates_of_standardPresentation hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw)

theorem lipschitzOfNear_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : LipschitzOfNear k Ω w :=
  lipschitzOfNear_of_chartMonomialProperties hw (chartHasMonicStandardPresentation_of_isTrivialOnBase hw) (chartMonomialProperties_of_isTrivialOnBase hw)

theorem expNegEpsMonotoneTendstoOne_of_isTrivialOnBase (hw : ImmediateExtensions.IsTrivialOnBase k Ω w) : ExpNegEpsMonotoneTendstoOne k Ω w :=
  expNegEpsMonotoneTendstoOne_of_logJacobian hw (logJacobianProperties_of_isTrivialOnBase hw) (logJacobianExistsUniqueMul_of_isTrivialOnBase hw) (localMonomializationSingleModel_of_isTrivialOnBase hw)

end Desingularization.SemistableReduction.Charts.TrivialOnBase
