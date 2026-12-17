import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.TaylorPolydiscs.ReductionInputs
import Desingularization.SemistableReduction.TaylorPolydiscs.HasseDerivativeNorm
import Desingularization.SemistableReduction.TaylorPolydiscs.InvariantsBaseChange
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFieldMap
import Desingularization.SemistableReduction.TaylorPolydiscs.QuotientHomogeneity
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerQuotient
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerFactorization
import Desingularization.SemistableReduction.TaylorPolydiscs.TowerLevels
import Desingularization.SemistableReduction.TaylorPolydiscs.FiniteFiberOrTowerLevels
import Desingularization.SemistableReduction.TaylorPolydiscs.WitnessGap
import Desingularization.SemistableReduction.TaylorPolydiscs.SeparatedPoints
import Desingularization.SemistableReduction.TaylorPolydiscs.UnipotentDenseOrbit
import Desingularization.SemistableReduction.TaylorPolydiscs.GenericCoordinates
import Desingularization.SemistableReduction.TaylorPolydiscs.TateExpansionHull
import Desingularization.SemistableReduction.TaylorPolydiscs.HullOver
import Desingularization.SemistableReduction.TaylorPolydiscs.AlgebraicImmediateClosure
import Desingularization.SemistableReduction.ImmediateRadicialExtensions.GaussFieldTaylorMaps
universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k] (p : ℕ) [Fact p.Prime] [CharP k p]

include p in
theorem hasseDerivNormAtOrigin : HasseDerivNormAtOrigin k := hasseDerivNormAtOrigin_of_charP (p := p)

theorem invariantsBaseChange : InvariantsBaseChange.{u} p := invariantsBaseChange_of_towerProperties (towerProperties p)

theorem existsTowerFieldMap : ExistsTowerFieldMap k p := existsTowerFieldMap_of_towerProperties (towerProperties p)

theorem quotientHomogeneous : QuotientHomogeneous k p := quotientHomogeneous_of_towerProperties (towerProperties p) (invariantsBaseChange p) (existsTowerFieldMap k p)

theorem existsTowerQuotient_of_orderPAutIsTranslation (hC : OrderPAutIsTranslation.{u} p) : ExistsTowerQuotient k p := existsTowerQuotient (towerProperties p) hC (constantDisplacementOnQuotient k p)

theorem existsTowerFactorization_of_fibersOverExtensions (hC : OrderPAutIsTranslation.{u} p) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hF : FiberThroughOriginOverExtensions k p) : ExistsTowerFactorization k p :=
  existsTowerFactorization_of_towerQuotient hB (existsTowerQuotient_of_orderPAutIsTranslation k p hC) (quotientHomogeneous k p) hF (towerProperties p) (existsBigExtension k)

theorem hasFlatLevelOfFinitePairs_of_existsHomogeneousPolydisc (hC : OrderPAutIsTranslation.{u} p) (hB : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p) (hF : FiberThroughOriginOverExtensions k p) (hS : ExistsHomogeneousPolydisc k p) :
    AffinoidFrames.HasFlatLevelOfFinitePairs k p := hasFlatLevelOfFinitePairs_of_towerProperties (existsTowerFactorization_of_fibersOverExtensions k p hC hB hF) hS SeparableLocus.exists_gaussField_taylorMap (towerProperties p)

theorem unipotentDenseOrbitIsPolynomialRing_of_oneParameterSubgroup (hU : UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p) : UnipotentDenseOrbitIsPolynomialRing.{u} p := unipotentDenseOrbitIsPolynomialRing (existsCentralAdditiveGroupAction_of_oneParameterSubgroup hU)

theorem existsTateExpansionHull_of_hullSupNormAttained (hA : HullSupNormAttained k) (hD : HullDenseOrbitAfterExtension k) (hU : UnipotentFrames.ExistsOneParameterSubgroupInClosure.{u} p) (hS : ExistsDenseOrthonormalFamilyOfSeparable.{u} p) : ExistsTateExpansionHull k :=
  existsTateExpansionHull_of_hull hA hD (existsGenericCoordinatesOfDenseOrbit_of_hullSupNormAttained hA (unipotentDenseOrbitIsPolynomialRing_of_oneParameterSubgroup p hU))
    (existsHullOfGenerators_of_algebraicImmediate (algebraicImmediateMemClosure_of_existsDenseOrthonormal hS) memClosurePolynomialsOfLeadingForms SeparableLocus.exists_gaussField_taylorMap) (fiberSystemBaseChangeVolume k p)

end Desingularization.SemistableReduction.UniversalPolydiscs.FlatLevelCriteria
