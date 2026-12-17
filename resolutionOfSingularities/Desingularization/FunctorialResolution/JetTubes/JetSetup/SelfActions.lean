import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

abbrev framePolySelfAction : DistribMulAction (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) :=
  (Semiring.toModule : Module (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm))).toDistribMulAction

attribute [local instance high] framePolySelfAction

abbrev frameChartSelfAction : DistribMulAction (S.FrameChartAlgebra TA g Jm) (S.FrameChartAlgebra TA g Jm) :=
  (Semiring.toModule : Module (S.FrameChartAlgebra TA g Jm) (S.FrameChartAlgebra TA g Jm)).toDistribMulAction

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
