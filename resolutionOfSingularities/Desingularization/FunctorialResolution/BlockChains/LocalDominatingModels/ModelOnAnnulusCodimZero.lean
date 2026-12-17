import Desingularization.SemistableReduction.LocalDominatingModels.ModelOnAnnulusCodimZero
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TaylorRadiusFormula
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.existsModelOnAnnulus_of_codimLE_zero (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (hc : A.CodimLE 0) : A.ExistsModelOnAnnulus := by
  intro t W K₀ ht hW _ hK
  refine ⟨4, -3, -2, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cubeProperties A B i ι v _ hcube
  refine ⟨pullAlong i A.space t, cf.2.2.2.1 t ht, ?_⟩
  intro u hu z hr
  have hzt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_tube_of_isRestriction Fm hcube hu.1 hr
  have gdt : A.ModelBoundsTaylorNorm t A.unitIdeal z → IsLogRegularAtCenterOnBlowup A.F t z := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGoodAtCenter_of_modelBoundsTaylorNorm_unitIdeal C ht hzt
  have key : A.ModelBoundsTaylorNorm t A.unitIdeal z → B.ModelBoundsTaylorNorm (pullAlong i A.space t) (pullAlong i A.space t) u := fun h =>
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.modelBoundsTaylorNorm_self_of_isGoodAtCenter C (cf.2.2.2.1 t ht) hu.1
      ((Fm.cubeGood A B i ι v _ hcube t ht.1 u hu.1 z hr (gdt h)).1)
  refine ⟨fun hz0 _ => key (hK z hz0).1, fun h _ => ⟨key h, key h⟩,
    fun hz0 _ _ => ⟨?_, ?_⟩⟩
  · have g := gdt (hK z hz0).1
    exact (C.see.up A B i ι v _ hcube t W ht.1 hW.1 u hu.1 z hr g).2
      (Fm.cod0 A hc t W ht hW z hzt g)
  · have g := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGoodAtCenter_of_hasTaylorRadiusFormula (hK z hz0).2
    exact (C.see.up A B i ι v _ hcube W t hW.1 ht.1 u hu.1 z hr g).2
      (Fm.cod0 A hc W t hW ht z hzt g)

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
