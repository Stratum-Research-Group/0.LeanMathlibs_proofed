import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeAndFrameChartAlgebras
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

@[reducible] def towerAlgebra : Algebra (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) := inferInstance

@[reducible] def towerDistribMulAction : DistribMulAction (S.FrameChartAlgebra TA g Jm) (S.FrameChartAlgebra TA g Jm) := inferInstance

@[reducible] def polynomialDistribMulAction :
    DistribMulAction (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) := inferInstance

@[reducible] def fractionTowerDistribMulAction : DistribMulAction (S.FrameChartField TA g Jm) (S.FrameChartField TA g Jm) := inferInstance

@[reducible] def awayDistribMulAction (s : S.FrameChartAlgebra TA g Jm) : DistribMulAction (Localization.Away s) (Localization.Away s) :=
  inferInstance

attribute [instance 5000] towerAlgebra towerDistribMulAction polynomialDistribMulAction fractionTowerDistribMulAction awayDistribMulAction

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
