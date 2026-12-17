import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogCoordinatesAtCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsCubeModelOfBallRadius_of_codimLE_zero (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) (hc : A.CodimLE 0) : A.ExistsCubeModelOfBallRadius := by
  intro t W K₀ ht hW _ hK
  refine ⟨4, -3, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cube_properties A B i ι v _ hcube
  refine ⟨pullbackIdeal i A.variety t, cf.2.2.2.1 t ht, ?_⟩
  intro u hu z hr
  have hzt := mem_tube_of_isRestriction Fm hcube hu.1 hr
  have gdt : A.BoundsIdealAt t A.unitIdeal z → HasLogCoordinatesAtCenter A.F t z := hasLogCoordinatesAtCenter_of_boundsIdealAt_unitIdeal C ht hzt
  have key : A.BoundsIdealAt t A.unitIdeal z → B.BoundsIdealAt (pullbackIdeal i A.variety t) (pullbackIdeal i A.variety t) u := fun h =>
    boundsIdealAt_self C (cf.2.2.2.1 t ht) hu.1
      ((Fm.cubeGood A B i ι v _ hcube t ht.1 u hu.1 z hr (gdt h)).1)
  refine ⟨fun hz0 _ => key (hK z hz0).1, fun h _ => ⟨key h, key h⟩, fun hz0 _ _ => ⟨?_, ?_⟩⟩
  · have g := gdt (hK z hz0).1
    exact (C.see.up A B i ι v _ hcube t W ht.1 hW.1 u hu.1 z hr g).2
      (Fm.cod0 A hc t W ht hW z hzt g)
  · have g := hasLogCoordinatesAtCenter_of_ballRadiusIsMonomialRoot (hK z hz0).2
    exact (C.see.up A B i ι v _ hcube W t hW.1 ht.1 u hu.1 z hr g).2
      (Fm.cod0 A hc W t hW ht z hzt g)

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
