import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.FiberSumEvaluation
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame Desingularization.LogResolution.AnalyticFrames.JoinedCoordinates

theorem isometriesPermuteFibersOfSeparatingBasis_of_tangentModels {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hTC : TangentModelsDifferByTriangularAut k p) (hD0 : ExistsVirtualCoordinatesPolydisc k p) (hTS : ThickOfPowMem k p) : IsometriesPermuteFibersOfSeparatingBasis k p := by
  intro K P _ _ _ _ _ v G η hV hT hiso hsm n t j hj S hP ht
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have D := modelPointsCondition_of_existsVirtualCoordinatesPolydisc hD0 hTS G hV hT hiso hsm hP hj ht S
  refine ⟨fun g a hg ha hga => ?_, D.uniq, D.ex⟩
  obtain ⟨θ, hθ, hθu, hθi⟩ := exists_polydisc_map_evalTsum_seriesMap hTC G hV hT hiso hsm hP hj ht S D g hg a ha hga
  have hNear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun h : S.M => η h) ((g.symm : P →ₐ[k] P).comp (η.comp S.M.val)) := by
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
  obtain ⟨θ', hθ', -, -⟩ :=
    exists_polydisc_map_evalTsum_seriesMap hTC G hV hT hiso hsm hP hj ht S D g.symm hgs as has (fun h => hgas h)
  refine ⟨fun b hb => ⟨θ b, (hθ b hb).1, (hθ b hb).2⟩,
    fun b b' c c' hb hb' hc hc' hbb hcc => ?_⟩
  obtain rfl := hθu b b' hb hb' hbb
  obtain rfl := hθu c c' hc hc' hcc
  exact ⟨hθi b c hb hc, fun r x h => blockNorm_image_eq hP S hj g hg θ θ' hθ hθu hθi hθ' b hb r x h⟩

end Desingularization.LogResolution.AnalyticFrames
