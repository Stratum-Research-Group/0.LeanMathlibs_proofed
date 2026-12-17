import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CodimensionUnderBlowup
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.HasCodimensionBound
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem rankConditionAtBallPoint_of_modelProperties (hM : BirationalSubalgebras.ModelProperties k) (hCodimLEStableUnderBlowup : CodimLEStableUnderBlowup k) (hctr : RankCodimOfCodimLE k) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallRankConditions.RankConditionAtBallPoint k := by
  intro A B i T N s V C c J' m hset hcod y hy
  have hyW : y ∈ normalizedBlowup A.space s := hset.op.1 hy
  have hQ : A.F.IsAdmissibleIdeal A.F.X s := hset.st.1
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.F.X s) := ⟨s, hQ, rfl⟩
  obtain ⟨w, hw, -, hwc⟩ := (hM.surj hmod hyW).1
  have hself : A.F.IsNormalizedBlowup A.F.X := (hM.self A.F).1
  have hop : IsOpenIn A.F.X A.F.X := CongruenceModNonUnits.isOpenIn_self A.F.var
  have h1 : A.c.HasCodimLE A.F.X w (m + 1) := hcod w hw
  have h2 : A.c.HasCodimLE (normalizedBlowup A.F.X s) w (m + 1) :=
    hCodimLEStableUnderBlowup A.K A.j A.F A.F.X A.F.X A.c hself hop A.F.inv w hw s (m + 1) hset.st h1
  exact hctr A.K A.j A.F A.F.X A.F.X A.c (normalizedBlowup A.F.X s) hself hop A.F.inv
    (Or.inr ⟨s, ⟨hQ.1, hQ.2.1, hset.st.2⟩, hQ.2.2, rfl⟩) w hw y hyW hwc (m + 1) h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
