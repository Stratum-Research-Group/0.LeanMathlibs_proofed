import Desingularization.SemistableReduction.SeriesFamilies.CodimConditionsOfUniqueGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimAtEveryPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimAtPointOfGaussNorm
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CodimBoundOfUniqueGaussPoint
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.CubeWordsLift
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.DominatingModelCodim
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codIffCodAtEveryPoint_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodIffCodAtEveryPoint k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codIffCodAtEveryPoint_of_codimLEOfCodAt k hM (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.liftCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEOfDominatingModel k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfDominatingModel_of_variety k hV hI hP hM (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI) (rankInMap k)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.GaussPointGenerizationProperties k) (hCh : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.GaussPointUnique k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CubeCodimLE k :=
  _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeCodimLE_of_codIffCodAtEveryPoint k (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.codIffCodAtEveryPoint_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique) (rankInMap k)
    (rankInRenameAddVariables k) (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.cubeWordsLift k) hB hV

end Desingularization.SemistableReduction.BallFamilies
