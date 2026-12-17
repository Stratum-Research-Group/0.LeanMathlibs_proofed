import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.CodimConditionsOfUniqueGaussPoint
import Desingularization.SemistableReduction.SeriesFamilies.RestrictionCodim
import Desingularization.SemistableReduction.SeriesFamilies.RestrictionWordReduction
namespace Desingularization.SemistableReduction.BallFamilies

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem resolutionCodimCondition_of_gaussPointUnique (hG : BallFamilies.GaussNormProperties k) (hGam : BallFamilies.GaussPointGenerizationProperties k) (hCh : BallFamilies.PresentationChainWordProperties k) (hSA : BallFamilies.CoeffSpanProperties k)
    (hGD : BallFamilies.GoodDescendsFromGenericTranslate k) (hKp : BallFamilies.CoeffPreservationProperties k) (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k) (hP : BirationalAlgebra.SeminormPointProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hNb : BirationalAlgebra.NormalizedBlowupChartDescription k) (hGaussPointUnique : BallPresentations.GaussPointUnique k)
    (hSnc : SingularLocusIdeals.SncLogCoordProperties k) (hRB : SingularLocusIdeals.NormalizedClosureProperties k) (hCB : SingularLocusIdeals.ConsequencesOfCut k) : CodimLEOfRestriction k :=
  codimLEOfRestriction k hB hV hM hCh hSA hSnc hRB hCB
    (codIffCodAtEveryPoint_of_gaussPointUnique k hG hGam hCh hSA hGD hKp hB hV hP hI hM hNb hGaussPointUnique)
    (codimLEOfCodAt_of_gaussPointUnique k hGaussPointUnique hGam hM hI) (restrictionWordsReduce k)

end Desingularization.SemistableReduction.BallFamilies
