import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.RestrictionToClosure
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition

theorem exists_bounded_extension {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : HullDynamics.unitSubgroup.{u} p) (hTay : HullDynamics.taylorExpansion.{u} p) : DeckExtension k p := by
  intro K P _ _ _ _ _ v η n t s j hj _ _ _ Y hDF δ₀ hδ
  obtain ⟨d, hdι, hdc⟩ := exists_degree Y hUU hTay δ₀ hδ.1 (hDF.disp δ₀ hδ)
  refine ⟨d, ⟨?_, fun x => hdc x, fun r c h => isIso_restriction Y δ₀ hδ d hdι (hDF.disp δ₀ hδ) hdc r c h⟩⟩
  intro f f' g x hf hf' hx
  have hg : IsBounded g := hasBoundedCoeffs_of_lift hj (by rw [← hf]; exact (Y.O_eq _).1 f.2)
  obtain ⟨ρ, hρ0, hρ1, hA⟩ :=
    @SeriesComposition.isAdmissible_of_isAutomorphism _ _ _ _ (SeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph) _ hδ.1
  have hg' : IsBounded (comparison δ₀ g) := SeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le hg
  have hx' : x = inclusion Y ⟨g, hg⟩ := Subtype.ext (by rw [hx]; exact generator_eq_embedding Y f g hg hf)
  rw [hx', hdι g hg hg']
  exact (generator_eq_embedding Y f' _ hg' hf').symm

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
