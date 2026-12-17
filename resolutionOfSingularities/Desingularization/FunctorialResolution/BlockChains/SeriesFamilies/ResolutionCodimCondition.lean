import Desingularization.SemistableReduction.SeriesFamilies.ResolutionCodimCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimConditionsOfUniqueGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictionCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.RestrictionWordReduction
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.resolutionCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k)
    (hSnc : SingularLocusIdeals.SncLogCoordProperties k) (hRB : SingularLocusIdeals.NormalizedClosureProperties k) (hCB : SingularLocusIdeals.ConsequencesOfCut k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfRestriction k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfRestriction k hB hV hM hCh hSA hSnc hRB hCB
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codIffCodAtEveryPoint_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.restrictionWordsReduce k)

end Desingularization.SemistableReduction.BallFamilies
