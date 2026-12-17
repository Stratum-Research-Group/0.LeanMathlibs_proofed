import Desingularization.SemistableReduction.SeriesFamilies.GaussPointGenerization
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.GaussPointUniqueness
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.UniqueGaussPointConsequences
namespace Desingularization.SemistableReduction.BallFamilies

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.gaussPointGenerizationProperties_of_goodDescends (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hN : NormalizedBlowupChartDescription k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) (hT : HasTorusPresentations k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k :=
  { gen := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.gaussFormula_and_isGenericTranslate_on_normalizedBlowup k hB hV hA hG hC hP hM hN
    gen0 := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.gaussFormula_and_isGenericTranslate k hA hC hG hB hV hP hM
    inv := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPoints.isInvariantPoint_of_isGaussPoint k hA hC hG hB hV hP hM
    gaussPointOfNormalizedBlowup := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.forall_gaussCenter_mem_spec_and_descends k hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD
    same := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussCenters.isGaussPoint_iff_of_samePresentations k hB hV hA hG hC hP hM hId hT
      (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.gaussPointUnique_of_gaussNormProperties k hA hC hG hB hV hP hM hId hIc hS) }

end Desingularization.SemistableReduction.BallFamilies
