import Desingularization.SemistableReduction.LevelSubgroups.DeckTransformationClosure
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.ClosePairExtension

theorem existsDeckExtension_of_taylorMap {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hTay : UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) : ExistsDeckExtension k p := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y hDF δ₀ hδ
  obtain ⟨d, hdι, hdc⟩ := exists_ringEquiv_levelField_of_displacementNorm_lt_one Y hUU hTay δ₀ hδ.1 (hDF.disp δ₀ hδ)
  refine ⟨d, ⟨?_, fun x => hdc x, fun r c h => norm_sum_map_mul_eq_of_isDeckTransformation Y δ₀ hδ d hdι (hDF.disp δ₀ hδ) hdc r c h⟩⟩
  intro f f' g x hf hf' hx
  have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := isBounded_of_isBounded_extendVars hj (by rw [← hf]; exact (Y.O_eq _).1 f.2)
  obtain ⟨ρ, hρ0, hρ1, hA⟩ :=
    @PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism _ _ _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph) _ hδ.1
  have hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le hg
  have hx' : x = ofBoundedSeriesRingHom Y ⟨g, hg⟩ := Subtype.ext (by rw [hx]; exact seriesEvaluation_eq_ofBoundedSeriesRingHom Y f g hg hf)
  rw [hx', hdι g hg hg']
  exact (seriesEvaluation_eq_ofBoundedSeriesRingHom Y f' _ hg' hf').symm

end Desingularization.SemistableReduction.AnalyticFrames
