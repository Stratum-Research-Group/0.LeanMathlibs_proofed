import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.GaussPointUniqueness
import Desingularization.SemistableReduction.SeriesFamilies.UniqueGaussPointConsequences
namespace Desingularization.SemistableReduction.BallFamilies

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem gaussPointGenerizationProperties_of_goodDescends (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hA : CoeffSpanProperties k) (hG : GaussNormProperties k) (hC : PresentationChainWordProperties k) (hP : SeminormPointProperties k)
    (hM : NormalizedBlowupModelProperties k) (hN : NormalizedBlowupChartDescription k) (hId : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hKp : CoeffPreservationProperties k) (hKr : KrullProperty k) (hS : StableIdealSheafProperties k)
    (hGD : GoodDescendsFromGenericTranslate k) (hT : HasTorusPresentations k) : GaussPointGenerizationProperties k :=
  { gen := GaussCenters.gaussFormula_and_isGenericTranslate_on_normalizedBlowup k hB hV hA hG hC hP hM hN
    gen0 := GaussPoints.gaussFormula_and_isGenericTranslate k hA hC hG hB hV hP hM
    inv := GaussPoints.isInvariantPoint_of_isGaussPoint k hA hC hG hB hV hP hM
    gaussPointOfNormalizedBlowup := GaussCenters.forall_gaussCenter_mem_spec_and_descends k hB hV hA hG hC hP hM hId hIc hKp hKr hS hGD
    same := GaussCenters.isGaussPoint_iff_of_samePresentations k hB hV hA hG hC hP hM hId hT
      (gaussPointUnique_of_gaussNormProperties k hA hC hG hB hV hP hM hId hIc hS) }

end Desingularization.SemistableReduction.BallFamilies
