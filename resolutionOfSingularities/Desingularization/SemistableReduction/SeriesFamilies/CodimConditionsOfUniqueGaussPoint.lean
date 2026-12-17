import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CodimAtPointOfGaussNorm
import Desingularization.SemistableReduction.SeriesFamilies.CodimBoundOfUniqueGaussPoint
import Desingularization.SemistableReduction.SeriesFamilies.CodimAtEveryPoint
import Desingularization.SemistableReduction.SeriesFamilies.DominatingModelCodim
import Desingularization.SemistableReduction.SeriesFamilies.CubeCodim
import Desingularization.SemistableReduction.SeriesFamilies.RankUnderMaps
import Desingularization.SemistableReduction.SeriesFamilies.CubeWordsLift
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem codIffCodAtEveryPoint_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) : CodIffCodAtEveryPoint k :=
  codIffCodAtEveryPoint_of_codimLEOfCodAt k hM (codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI)

theorem liftCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) : CodimLEOfDominatingModel k :=
  codimLEOfDominatingModel_of_variety k hV hI hP hM (codAtOfCodimLE_of_gaussNormProperties k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb)
    (codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI) (rankInMap k)

theorem cubeCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k) : CubeCodimLE k :=
  cubeCodimLE_of_codIffCodAtEveryPoint k (codIffCodAtEveryPoint_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique) (rankInMap k)
    (rankInRenameAddVariables k) (cubeWordsLift k) hB hV

end Desingularization.SemistableReduction.BallFamilies
