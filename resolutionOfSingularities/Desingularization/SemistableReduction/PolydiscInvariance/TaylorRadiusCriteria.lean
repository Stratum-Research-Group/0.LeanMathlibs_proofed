import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.TaylorRadiusAtGaussPoint
import Desingularization.SemistableReduction.PolydiscInvariance.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem rhoCriteria_of_gaussPointExists (hL : Cubes.LocalAlgebraInputs k) (hF : Cubes.FamilyResults k) (hC : Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k)
    (hCond : ConstantNormIffBallInUnitBall k) (hTS : RhoCriteria.TaylorMapsSubstituteAtGeneralization k) (hCB : RhoCriteria.SeriesCommuteSwapsWeightedBound k) (hGE : RhoCriteria.GaussPointExists k)
    (hGT : RhoCriteria.GaussPointMemTube k) : RhoCriteria k :=
  ⟨TaylorRadiusFormula.hasTaylorRadiusFormula_iff_exists_monomial_bound hL hC, TaylorRadiusFormula.hasTaylorRadiusFormula_of_isLogBlowupPoint hL hC, TaylorRadiusFormula.hasTaylorRadiusFormula_of_movesVisibly hL hC hWeightedBoundProperties hBU hF.seriesExpansion_exists,
    fun A t W J z ζ ht hW hJ hz hg =>
      ⟨fun hGd hPr => RhoCriteria.see_of_isGauss hL hF hC A W J z ζ hW hJ hz hg hGd hPr,
       RhoCriteria.hasTaylorRadiusFormula_of_isGaussPoint (TaylorRadiusFormula.hasTaylorRadiusFormula_iff_exists_monomial_bound hL hC) hL hF hC hTS hCB hGE hGT hCond hWeightedBoundProperties A t W z ζ ht hW hz hg⟩⟩

end Desingularization.SemistableReduction.CubeTranslations
