import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.DeckTransformationOfNorm
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.AdditiveCurves.SeriesComposition Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.AnalyticFrame.AutomorphismNormalization

theorem deckNormalizer_of_blockHom {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hBlockHom : blockHom k p) (hTay : chartDatumTaylorExpansion k p .top) (hTop : MaximalExtensionProperties k p) : DeckNormalizer k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y _ _ hDF F U ⟨Fr⟩ D hDC hG
  haveI : CompleteSpace P := completeSpace U
  obtain ⟨hKj, -, hw⟩ := hTop K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hΦ, hηK, hOnly⟩ := hTay K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hB, hjac, -⟩ := hBlockHom K P v η hFr.vff hFr.thick hv n t j hj Y.S U.big hFr.sep
  refine ⟨{
    Γ := D.Γ
    E := intermediateField D
    grp := hG
    inf := D.inf
    fin := subextension_finite D
    mono := subextension_mono D
    le := subextension_le D
    cover := subextension_cover D
    normal := fun n γ hγ δ hδ => subextension_normal D n γ hγ δ hδ
    act := ?_ }⟩
  intro h hh
  let E : FieldExtensionData k P := { Q := P, big := U.big, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨τY, σ, hτY, hdet, hσA, hσ0, hL, hst⟩ :=
    Y.T.act E h ⟨hh.1, fun x ⟨h', hx⟩ => hh.2 x ⟨h', hx⟩⟩
  obtain ⟨H, hH, -⟩ := Fr.act h τY σ hh hτY hdet hσA hσ0 (fun h' => by simpa [E] using hL h')
    (fun i => by simpa [E] using hst i)
  refine ⟨H, σ, hH, fun m δ hδ => ?_⟩
  obtain ⟨δ', hδ', hdd, Δ, Δ', h1, h2, h3⟩ :=
    exists_deckTransformation_of_norm Y Fr D hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH hδ.1
  exact ⟨δ', ⟨hδ', hdd.trans hδ.2⟩, Δ, Δ', h1, h2, h3⟩

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame
