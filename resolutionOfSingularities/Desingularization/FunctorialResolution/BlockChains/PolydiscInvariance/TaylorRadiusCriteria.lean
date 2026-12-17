import Desingularization.SemistableReduction.PolydiscInvariance.TaylorRadiusCriteria
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.TaylorRadiusAtGaussPoint
import Desingularization.FunctorialResolution.BlockChains.PolydiscInvariance.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.rhoCriteria_of_gaussPointExists (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (hF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hWeightedBoundProperties : WeightedBoundProperties k) (hBU : BoundednessLiftsToBlowup k)
    (hCond : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ConstantNormIffBallInUnitBall k) (hTS : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.TaylorMapsSubstituteAtGeneralization k) (hCB : RhoCriteria.SeriesCommuteSwapsWeightedBound k) (hGE : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointExists k)
    (hGT : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.GaussPointMemTube k) : _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria k :=
  ⟨_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_iff_exists_monomial_bound hL hC, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_of_isLogBlowupPoint hL hC, _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_of_movesVisibly hL hC hWeightedBoundProperties hBU hF.seriesExpansion_exists,
    fun A t W J z ζ ht hW hJ hz hg =>
      ⟨fun hGd hPr => _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.see_of_isGauss hL hF hC A W J z ζ hW hJ hz hg hGd hPr,
       _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.RhoCriteria.hasTaylorRadiusFormula_of_isGaussPoint (_root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.TaylorRadiusFormula.hasTaylorRadiusFormula_iff_exists_monomial_bound hL hC) hL hF hC hTS hCB hGE hGT hCond hWeightedBoundProperties A t W z ζ ht hW hz hg⟩⟩

end Desingularization.SemistableReduction.CubeTranslations
