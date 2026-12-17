import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularAtCenter
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsCubeIdealOfBallRadius_of_hasCodimLE_zero (Fm : FamilyProperties k) (C : OrderCalculus k) (A : LocalizedFrame k) (hc : A.HasCodimLE 0) : A.ExistsCubeIdealOfBallRadius := by
  intro t W K₀ ht hW _ hK
  refine ⟨4, -3, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cubeProperties A B i ι v _ hcube
  refine ⟨pullbackIdeal i A.space t, cf.2.2.2.1 t ht, ?_⟩
  intro u hu z hr
  have hzt := mem_tube_of_isRestriction Fm hcube hu.1 hr
  have gdt : A.IsDominatedAt t A.oneIdeal z → IsLogRegularAtCenter A.F t z := isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt
  have key : A.IsDominatedAt t A.oneIdeal z → B.IsDominatedAt (pullbackIdeal i A.space t) (pullbackIdeal i A.space t) u := fun h =>
    isDominatedAt_self_of_isLogRegularAtCenter C (cf.2.2.2.1 t ht) hu.1
      ((Fm.cubeGood A B i ι v _ hcube t ht.1 u hu.1 z hr (gdt h)).1)
  refine ⟨fun hz0 _ => key (hK z hz0).1, fun h _ => ⟨key h, key h⟩, fun hz0 _ _ => ⟨?_, ?_⟩⟩
  · have g := gdt (hK z hz0).1
    exact (C.see.up A B i ι v _ hcube t W ht.1 hW.1 u hu.1 z hr g).2
      (Fm.cod0 A hc t W ht hW z hzt g)
  · have g := isLogRegularAtCenter_of_hasBallRadius (hK z hz0).2
    exact (C.see.up A B i ι v _ hcube W t hW.1 ht.1 u hu.1 z hr g).2
      (Fm.cod0 A hc W t hW ht z hzt g)

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
