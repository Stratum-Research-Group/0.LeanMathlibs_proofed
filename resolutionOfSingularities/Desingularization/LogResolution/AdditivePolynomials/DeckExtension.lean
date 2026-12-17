import Desingularization.LogResolution.AdditivePolynomials.DeckTransformationNorm
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

theorem existsDeckExtensionToLevelField {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p) : ExistsDeckExtensionToLevelField k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj _ _ _ Y hsF heF hkap hDF δ₀ hδ
  obtain ⟨d, hdι, hdc⟩ := exists_ringEquiv_ofBoundedBaseSeries_comp Y hUU hTay δ₀ hδ.1 (hDF.disp δ₀ hδ)
  refine ⟨d, ⟨?_, fun x => hdc x, fun r c h => norm_sum_ringEquiv_mul_eq_of_isDeckTransformation Y δ₀ hδ d hdι (hDF.disp δ₀ hδ) hdc r c h⟩⟩
  intro f f' g x hf hf' hx
  have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_baseToAll hj (by rw [← hf]; exact (Y.O_eq _).1 f.2)
  obtain ⟨ρ, hρ0, hρ1, hA⟩ :=
    @PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism _ _ _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph) _ hδ.1
  have hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le hg
  have hx' : x = ofBoundedBaseSeries Y ⟨g, hg⟩ := Subtype.ext (by rw [hx]; exact boundedEval_eq_ofBoundedBaseSeries Y f g hg hf)
  rw [hx', hdι g hg hg']
  exact (boundedEval_eq_ofBoundedBaseSeries Y f' _ hg' hf').symm

end Desingularization.LogResolution.AnalyticFrames
