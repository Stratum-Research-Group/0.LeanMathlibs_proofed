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
namespace Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]
include k p
theorem normalizationFinite : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite p
theorem saturatedMonoidAlgebraIsNormal : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SaturatedMonoidAlgebraIsNormal k := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.saturatedMonoidAlgebraIsNormal k
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.saturatedMonoidAlgebraIsNormal
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.saturatedMonoidAlgebraIsNormal k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.saturatedMonoidAlgebraIsNormal p
theorem dimensionFormula : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormula k := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormula p
theorem existsJacobianCoordinatesAtPolynomialPrime : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.ExistsJacobianCoordinatesAtPolynomialPrime k := by
  have h := dimensionFormula k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsJacobianCoordinatesAtPolynomialPrime_of_dimensionFormula k h
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsJacobianCoordinatesAtPolynomialPrime_of_dimensionFormula h
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsJacobianCoordinatesAtPolynomialPrime_of_dimensionFormula k p h
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsJacobianCoordinatesAtPolynomialPrime_of_dimensionFormula p h
theorem normalEqInfLocalizationsHeightOne : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalEqInfLocalizationsHeightOne.{u} := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne k
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.normalEqInfLocalizationsHeightOne p
theorem etaleOfFormallyUnramifiedOverNormalDomain : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleOfFormallyUnramifiedOverNormalDomain.{u} := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.etaleOfFormallyUnramifiedOverNormalDomain k
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.etaleOfFormallyUnramifiedOverNormalDomain
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.etaleOfFormallyUnramifiedOverNormalDomain k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.etaleOfFormallyUnramifiedOverNormalDomain p
theorem chartSpectrumProperties : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k p
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties p
theorem logChartMaximalIdealSpan : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.LogChartMaximalIdealSpan k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartMaximalIdealSpan_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartMaximalIdealSpan_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartMaximalIdealSpan_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartMaximalIdealSpan_of_subalgebraSpectrumProperties p hb
theorem integralClosureProperties : Desingularization.SemistableReduction.BirationalAlgebra.IntegralClosureProperties k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.integralClosureProperties_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.integralClosureProperties_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.integralClosureProperties_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.integralClosureProperties_of_subalgebraSpectrumProperties p hb
theorem logChartTrdegEq : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.LogChartTrdegEq k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartTrdegEq_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartTrdegEq_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartTrdegEq_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartTrdegEq_of_subalgebraSpectrumProperties p hb
theorem logChartResidueFieldSeparable : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.LogChartResidueFieldSeparable k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartResidueFieldSeparable_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartResidueFieldSeparable_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartResidueFieldSeparable_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartResidueFieldSeparable_of_subalgebraSpectrumProperties p hb
theorem gaussNormProperties : Desingularization.SemistableReduction.BallFamilies.GaussNormProperties k := by
  first
  | exact Desingularization.SemistableReduction.BallFamilies.gaussNormProperties k
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.gaussNormProperties
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.gaussNormProperties k p
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.gaussNormProperties p
theorem coeffSpanProperties : Desingularization.SemistableReduction.BallFamilies.CoeffSpanProperties k := by
  first
  | exact Desingularization.SemistableReduction.BallFamilies.coeffSpanProperties k
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffSpanProperties
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffSpanProperties k p
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffSpanProperties p
theorem deformationExtensionProperties : Desingularization.SemistableReduction.BallFamilies.DeformationExtensionProperties k := by
  have ha := coeffSpanProperties k p
  first
  | exact Desingularization.SemistableReduction.BallFamilies.deformationExtensionProperties_of_coeffSpanProperties k ha
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.deformationExtensionProperties_of_coeffSpanProperties ha
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.deformationExtensionProperties_of_coeffSpanProperties k p ha
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.deformationExtensionProperties_of_coeffSpanProperties p ha
theorem etaleOverMonomialSubalgebra : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.EtaleOverMonomialSubalgebra k := by
  have h1 := chartSpectrumProperties k p
  have h2 := etaleOfFormallyUnramifiedOverNormalDomain k p
  have h3 := saturatedMonoidAlgebraIsNormal k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.etaleOverMonomialSubalgebra_of_saturatedIsNormal k h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.etaleOverMonomialSubalgebra_of_saturatedIsNormal h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.etaleOverMonomialSubalgebra_of_saturatedIsNormal k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.EtaleLogCharts.etaleOverMonomialSubalgebra_of_saturatedIsNormal p h1 h2 h3
theorem logChartTaylorExistsUnique : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartTaylorExistsUnique_of_subalgebraSpectrumProperties p hb
theorem logChartSaturatedExtension : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartSaturatedExtension k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartSaturatedExtension_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartSaturatedExtension_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartSaturatedExtension_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartSaturatedExtension_of_subalgebraSpectrumProperties p hb
theorem krullProperty : Desingularization.SemistableReduction.BirationalAlgebra.KrullProperty k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.krullProperty_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.krullProperty_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.krullProperty_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.krullProperty_of_subalgebraSpectrumProperties p hb
theorem dimensionFormulaAtPoint : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.DimensionFormulaAtPoint k := by
  have h1 := chartSpectrumProperties k p
  have h2 := dimensionFormula k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint k h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint k p h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.dimensionFormulaAtPoint p h1 h2
theorem logChartPointHasLogCoord : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartPointHasLogCoord k := by
  have h1 := chartSpectrumProperties k p
  have h2 := logChartTaylorExistsUnique k p
  have h3 := logChartTrdegEq k p
  have h4 := logChartMaximalIdealSpan k p
  have h5 := logChartResidueFieldSeparable k p
  have h6 := existsJacobianCoordinatesAtPolynomialPrime k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartPointHasLogCoord_of_taylorExistsUnique k h1 h2 h3 h4 h5 h6
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartPointHasLogCoord_of_taylorExistsUnique h1 h2 h3 h4 h5 h6
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartPointHasLogCoord_of_taylorExistsUnique k p h1 h2 h3 h4 h5 h6
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordinates.logChartPointHasLogCoord_of_taylorExistsUnique p h1 h2 h3 h4 h5 h6
theorem monoidMonomialsAreMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonoidMonomialsAreMonomial k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monoidMonomialsAreMonomial_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monoidMonomialsAreMonomial_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monoidMonomialsAreMonomial_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monoidMonomialsAreMonomial_of_subalgebraSpectrumProperties p hb
theorem logChartFaceGeneralization : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartFaceGeneralization k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartFaceGeneralization k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartFaceGeneralization hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartFaceGeneralization k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logChartFaceGeneralization p hb
theorem unitMonomialExponentMemUnitFaceGroup : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.UnitMonomialExponentMemUnitFaceGroup k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.unitMonomialExponentMemUnitFaceGroup k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.unitMonomialExponentMemUnitFaceGroup hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.unitMonomialExponentMemUnitFaceGroup k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.unitMonomialExponentMemUnitFaceGroup p hb
theorem taylorPreservesMonomialDivisor : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorPreservesMonomialDivisor k := by
  have h1 := chartSpectrumProperties k p
  have h2 := normalEqInfLocalizationsHeightOne k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorPreservesMonomialDivisor_of_subalgebraSpectrumProperties k h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorPreservesMonomialDivisor_of_subalgebraSpectrumProperties h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorPreservesMonomialDivisor_of_subalgebraSpectrumProperties k p h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorPreservesMonomialDivisor_of_subalgebraSpectrumProperties p h1 h2
theorem gradingProperties : Desingularization.SemistableReduction.BirationalAlgebra.GradingProperties k := by
  have hb := chartSpectrumProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties k p hb
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.gradingProperties_of_subalgebraSpectrumProperties p hb
theorem coeffPreservationProperties : Desingularization.SemistableReduction.BallFamilies.CoeffPreservationProperties k := by
  have h1 := chartSpectrumProperties k p
  have h2 := krullProperty k p
  have h3 := integralClosureProperties k p
  have h5 := coeffSpanProperties k p
  have h6 := deformationExtensionProperties k p
  first
  | exact Desingularization.SemistableReduction.BallFamilies.coeffPreservationProperties k h1 h2 h3 (normalizationFinite k p) h5 h6
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffPreservationProperties h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) h5 h6
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffPreservationProperties k p h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) h5 h6
  | exact _root_.Desingularization.SemistableReduction.BallFamilies.coeffPreservationProperties p h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) h5 h6
theorem normalizationInvariant : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant k := by
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite (normalizationFinite k p) (coeffPreservationProperties k p)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite k (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.coeffPreservationProperties k p)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite k p (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.coeffPreservationProperties k p)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite p (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.coeffPreservationProperties k p)
  | (refine _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite ?_ ?_
     · exact _root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p
     · exact _root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.coeffPreservationProperties k p)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant.normalizationInvariant_of_normalizationFinite (k := k) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.coeffPreservationProperties k p)
theorem existsLogChartNearPoint : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k := by
  have h1 := chartSpectrumProperties k p
  have h2 := dimensionFormula k p
  have h3 := etaleOverMonomialSubalgebra k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsLogChartNearPoint_of_etaleOverMonomialSubalgebra k h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsLogChartNearPoint_of_etaleOverMonomialSubalgebra h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsLogChartNearPoint_of_etaleOverMonomialSubalgebra k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsLogChartNearPoint_of_etaleOverMonomialSubalgebra p h1 h2 h3
theorem monomialUnitExponentZero : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnitExponentZero k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialUnitExponentZero_of_existsLogChartNearPoint k h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialUnitExponentZero_of_existsLogChartNearPoint h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialUnitExponentZero_of_existsLogChartNearPoint k p h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialUnitExponentZero_of_existsLogChartNearPoint p h1 h2
theorem radicalOfFaceComplementIsPrime : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.RadicalOfFaceComplementIsPrime k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  have h3 := logChartFaceGeneralization k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.radicalOfFaceComplementIsPrime_of_logChartFace k h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.radicalOfFaceComplementIsPrime_of_logChartFace h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.radicalOfFaceComplementIsPrime_of_logChartFace k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.radicalOfFaceComplementIsPrime_of_logChartFace p h1 h2 h3
theorem varietyProperties : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := by
  have h1 := chartSpectrumProperties k p
  have h2 := gradingProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties k p h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalVarietyProperties_of_gradingProperties p h1 h2
theorem existsUniqueTaylorMapAtPoint : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsUniqueTaylorMapAtPoint k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  have h3 := logChartTaylorExistsUnique k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsUniqueTaylorMapAtPoint_of_logChart k h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsUniqueTaylorMapAtPoint_of_logChart h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsUniqueTaylorMapAtPoint_of_logChart k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.existsUniqueTaylorMapAtPoint_of_logChart p h1 h2 h3
theorem idealSheafProperties : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties k := by
  have h1 := chartSpectrumProperties k p
  have h2 := gradingProperties k p
  have h3 := varietyProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties k h1 h2 h3
  | exact Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.coherentIdealProperties_of_normalVarietyProperties p h1 h2 h3
theorem logCoordSeparatingTranscendenceBasis : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogCoordSeparatingTranscendenceBasis k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logCoordSeparatingTranscendenceBasis_of_logChart k h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logCoordSeparatingTranscendenceBasis_of_logChart h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logCoordSeparatingTranscendenceBasis_of_logChart k p h1 h2
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logCoordSeparatingTranscendenceBasis_of_logChart p h1 h2
theorem normalizedBlowupBasicProperties : Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupChartDescription k := by
  have h1 := chartSpectrumProperties k p
  have h2 := gradingProperties k p
  have h3 := idealSheafProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChartDescription_of_normalizationFinite k h1 h2 h3 (normalizationFinite k p : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (normalizationInvariant k p : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant k)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChartDescription_of_normalizationFinite h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationInvariant k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant k)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChartDescription_of_normalizationFinite k p h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationInvariant k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant k)
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChartDescription_of_normalizationFinite p h1 h2 h3 (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationFinite k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (_root_.Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses.normalizationInvariant k p : _root_.Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant k)
theorem taylorStableIdealMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.TaylorStableIdealMonomial k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  have h3 := logChartTaylorExistsUnique k p
  have h4 := logCoordSeparatingTranscendenceBasis k p
  have h5 := coeffSpanProperties k p
  have h6 := deformationExtensionProperties k p
  have h7 := gaussNormProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorStableIdealMonomial k h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorStableIdealMonomial h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorStableIdealMonomial k p h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.taylorStableIdealMonomial p h1 h2 h3 h4 h5 h6 h7
theorem logBlowupPointReparametrization : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogBlowupPointReparametrization k := by
  have h1 := chartSpectrumProperties k p
  have h2 := normalizedBlowupBasicProperties k p
  have h3 := existsLogChartNearPoint k p
  have h4 := logChartPointHasLogCoord k p
  have h5 := logChartSaturatedExtension k p
  have h6 := logChartTaylorExistsUnique k p
  have h7 := deformationExtensionProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logBlowupPointReparametrization k h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logBlowupPointReparametrization h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logBlowupPointReparametrization k p h1 h2 h3 h4 h5 h6 h7
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.logBlowupPointReparametrization p h1 h2 h3 h4 h5 h6 h7
theorem monomialDivisorUnitTimesMonomial : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialDivisorUnitTimesMonomial k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsUniqueTaylorMapAtPoint k p
  have h3 := taylorPreservesMonomialDivisor k p
  have h4 := taylorStableIdealMonomial k p
  have h5 := monoidMonomialsAreMonomial k p
  have h6 := coeffSpanProperties k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialDivisorUnitTimesMonomial k h1 h2 h3 h4 h5 h6
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialDivisorUnitTimesMonomial h1 h2 h3 h4 h5 h6
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialDivisorUnitTimesMonomial k p h1 h2 h3 h4 h5 h6
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialDivisorUnitTimesMonomial p h1 h2 h3 h4 h5 h6
theorem sncIffMonoidFree : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.SncIffMonoidFree k := by
  have h1 := chartSpectrumProperties k p
  have h2 := monomialDivisorUnitTimesMonomial k p
  have h3 := monoidMonomialsAreMonomial k p
  have h4 := monomialUnitExponentZero k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.sncIffMonoidFree k h1 h2 h3 h4
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.sncIffMonoidFree h1 h2 h3 h4
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.sncIffMonoidFree k p h1 h2 h3 h4
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.sncIffMonoidFree p h1 h2 h3 h4
theorem nonUnitMonomialsInRadical : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.NonUnitMonomialsInRadical k := by
  have h1 := monomialDivisorUnitTimesMonomial k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.nonUnitMonomialsInRadical_of_unitTimesMonomial k h1
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.nonUnitMonomialsInRadical_of_unitTimesMonomial h1
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.nonUnitMonomialsInRadical_of_unitTimesMonomial k p h1
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.nonUnitMonomialsInRadical_of_unitTimesMonomial p h1
theorem noFreeParametersOnStratum : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NoFreeParametersOnStratum k := by
  have h1 := chartSpectrumProperties k p
  have h2 := existsLogChartNearPoint k p
  have h3 := nonUnitMonomialsInRadical k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.noFreeParametersOnStratum_of_nonUnitMonomials k h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.noFreeParametersOnStratum_of_nonUnitMonomials h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.noFreeParametersOnStratum_of_nonUnitMonomials k p h1 h2 h3
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.StratumMonomials.noFreeParametersOnStratum_of_nonUnitMonomials p h1 h2 h3
theorem localToricStructure : Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.LocalToricStructure k := by
  have h1 := existsLogChartNearPoint k p
  have h2 := logChartPointHasLogCoord k p
  have h3 := monomialDivisorUnitTimesMonomial k p
  have h4 := noFreeParametersOnStratum k p
  have h5 := radicalOfFaceComplementIsPrime k p
  have h6 := unitMonomialExponentMemUnitFaceGroup k p
  have h7 := sncIffMonoidFree k p
  have h8 := logBlowupPointReparametrization k p
  first
  | exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.localToricStructure k h1 h2 h3 h4 h5 h6 h7 h8
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.localToricStructure h1 h2 h3 h4 h5 h6 h7 h8
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.localToricStructure k p h1 h2 h3 h4 h5 h6 h7 h8
  | exact _root_.Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ToricProperties.localToricStructure p h1 h2 h3 h4 h5 h6 h7 h8
end Desingularization.SemistableReduction.LevelSubrings.LogChartHypotheses
