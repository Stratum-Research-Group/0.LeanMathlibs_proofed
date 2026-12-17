import Desingularization.SemistableReduction.SeriesFamilies.BallPointRankCondition
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallCoordinateCodim
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.BallRankConditionDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.rankConditionAtBallPoint_of_codimLE (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hCodimLEBlowupOfStable : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodimLEBlowupOfStable k) (hctr : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.CodAtOfCodimLE k) : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.BallRankConditions.RankConditionAtBallPoint k := by
  intro A B i T N s V C c J' m hset hcod y hy
  have hyW : y ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s := hset.op.1 hy
  have hQ : A.F.IsAdmissibleIdeal A.F.X s := hset.st.1
  have hmod : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) := ⟨s, hQ, rfl⟩
  obtain ⟨w, hw, -, hwc⟩ := (hM.surj hmod hyW).1
  have hself : A.F.IsNormalizedBlowupModel A.F.X := (hM.self A.F).1
  have hop : Desingularization.LogRegularModels.IsOpenSubspace A.F.X A.F.X := BallCodimension.isOpenIn_self A.F.var
  have h1 : A.c.CodimLE A.F.X w (m + 1) := hcod w hw
  have h2 : A.c.CodimLE (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) w (m + 1) :=
    hCodimLEBlowupOfStable A.K A.j A.F A.F.X A.F.X A.c hself hop A.F.inv w hw s (m + 1) hset.st h1
  exact hctr A.K A.j A.F A.F.X A.F.X A.c (Desingularization.LogRegularModels.normalizedBlowup A.F.X s) hself hop A.F.inv
    (Or.inr ⟨s, ⟨hQ.1, hQ.2.1, hset.st.2⟩, hQ.2.2, rfl⟩) w hw y hyW hwc (m + 1) h2

end Desingularization.SemistableReduction.BallFamilies
