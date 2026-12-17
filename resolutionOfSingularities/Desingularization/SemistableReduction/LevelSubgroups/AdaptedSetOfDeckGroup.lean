import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelSubgroups.CommutingExtensions
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.AnalyticFrames.CloseSubgroup Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

theorem existsAdaptedSetOfDeckGroup_of_fiberHomogeneity {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : FiberNormHomogeneity k p) (hTay : LevelTaylorProperties k p .top) (hTop : FullLevelProperties k p) : ExistsAdaptedSetOfDeckGroup k p := by
  intro K P _ _ _ _ _ v η n t s j hj hv hFr hsj Y _ _ hDF F U ⟨Fr⟩ D hDC hG
  haveI : CompleteSpace P := completeSpace_of_frameSetting U
  obtain ⟨hKj, -, hw⟩ := hTop K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hΦ, hηK, hOnly⟩ := hTay K P v η n t s j hj hv hFr hsj Y
  obtain ⟨hB, hjac, -⟩ := hFiberNormHomogeneity K P v η hFr.vff hFr.thick hv n t j hj Y.S U.big hFr.sep
  refine ⟨{
    Γ := D.Γ
    E := closeSubgroup D
    grp := hG
    inf := D.inf
    fin := closeSubgroup_finite D
    mono := closeSubgroup_monotone D
    le := closeSubgroup_le_group D
    cover := exists_mem_closeSubgroup D
    normal := fun n γ hγ δ hδ => conj_mem_closeSubgroup D n γ hγ δ hδ
    act := ?_ }⟩
  intro h hh
  let E : BigIsometricExtension k P := { Q := P, big := U.big, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨τY, σ, hτY, hdet, hσA, hσ0, hL, hst⟩ :=
    Y.T.act E h ⟨hh.1, fun x ⟨h', hx⟩ => hh.2 x ⟨h', hx⟩⟩
  obtain ⟨H, hH, -⟩ := Fr.act h τY σ hh hτY hdet hσA hσ0 (fun h' => by simpa [E] using hL h')
    (fun i => by simpa [E] using hst i)
  refine ⟨H, σ, hH, fun m δ hδ => ?_⟩
  obtain ⟨δ', hδ', hdd, Δ, Δ', h1, h2, h3⟩ :=
    exists_mem_group_displacement_le_extends_comm Y Fr D hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH hδ.1
  exact ⟨δ', ⟨hδ', hdd.trans hδ.2⟩, Δ, Δ', h1, h2, h3⟩

end Desingularization.SemistableReduction.AnalyticFrames
