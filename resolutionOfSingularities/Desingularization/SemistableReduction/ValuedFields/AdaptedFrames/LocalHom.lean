import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.BlockDecomposition
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.DeckTransformationExistence Desingularization.SemistableReduction.RegularModels.AnalyticFrame.BlockJoin

theorem exists_local_hom {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTC : tangentComparison k p) (hD0 : InitialDatum k p) (hTS : ThickSubset k p) : pointHom k p := by
  intro K P _ _ _ _ _ v η hV hT hiso n t j hj S hP ht
  haveI : CompleteSpace P := SeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have D := jacobian_at_zero hD0 hTS hV hT hiso hP hj ht S
  refine ⟨fun g a hg ha hga => ?_, D.uniq, D.ex⟩
  obtain ⟨θ, hθ, hθu, hθi⟩ := exists_hom_of_blocks hTC hV hT hiso hP hj ht S D g hg a ha hga
  have hNear : IsNear (fun h : S.M => η h) ((g.symm : P →ₐ[k] P).comp (η.comp S.M.val)) := by
    obtain ⟨c0, hc0, hle⟩ := D.near a ha
    refine ⟨c0, hc0, fun h => ?_⟩
    have h1 := hle h
    simp only at h1
    rw [← hga h] at h1
    show ‖g.symm (η h) - η h‖ ≤ c0 * ‖η h‖
    calc ‖g.symm (η h) - η h‖ = ‖g (g.symm (η h) - η h)‖ := (hg _).symm
      _ = ‖η h - g (η h)‖ := by rw [map_sub, AlgEquiv.apply_symm_apply]
      _ = ‖g (η h) - η h‖ := norm_sub_rev _ _
      _ ≤ c0 * ‖η h‖ := h1
  obtain ⟨as, has, hgas⟩ := D.ex _ hNear
  have hgs : ∀ x, ‖g.symm x‖ = ‖x‖ := fun x => by
    rw [← hg (g.symm x), AlgEquiv.apply_symm_apply]
  obtain ⟨θ', hθ', -, -⟩ := exists_hom_of_blocks hTC hV hT hiso hP hj ht S D g.symm hgs as has (fun h => hgas h)
  refine ⟨fun b hb => ⟨θ b, (hθ b hb).1, (hθ b hb).2⟩, fun b b' c c' hb hb' hc hc' hbb hcc => ?_⟩
  obtain rfl := hθu b b' hb hb' hbb
  obtain rfl := hθu c c' hc hc' hcc
  exact ⟨hθi b c hb hc, fun r x h => exists_block_decomposition hP S hj g hg θ θ' hθ hθu hθi hθ' b hb r x h⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
