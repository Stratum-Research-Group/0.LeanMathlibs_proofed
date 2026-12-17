import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AdditivePolynomials.IsometricExtensionCommuting
import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BallSubgroup Desingularization.PolydiscAutomorphisms.UnitPolydiscAutomorphism

theorem nonemptyOfDeckGroup_of_wholeLevelProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFiberNormHomogeneity : IsometriesTransitiveOnBlocksOfSeparatingBasis k p) (hTay : TaylorProperties k p .top) (hTop : WholeLevelProperties k p) : NonemptyOfDeckGroup k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hFr hsj Y hsF heF hkap _ _ hDF F U ⟨Fr⟩ D hDC hG
  haveI : CompleteSpace P := completeSpace_of_framedSeriesSetting U
  obtain ⟨hKj, -, hw⟩ := hTop K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hΦ, hηK, hOnly⟩ := hTay K P v G η n t s e' j hj hv hFr hsj Y hsF heF hkap
  obtain ⟨hB, hjac, -⟩ := hFiberNormHomogeneity K P v G η hFr.vff hFr.thick hv (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y) n t j hj Y.S U.big
      (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hFr)
  refine ⟨{
    Γ := D.Γ
    E := ballSubgroup D
    grp := hG
    inf := D.inf
    fin := finite_ballSubgroup D
    mono := ballSubgroup_mono D
    le := ballSubgroup_le_group D
    cover := exists_mem_ballSubgroup D
    normal := fun n γ hγ δ hδ => conj_mem_ballSubgroup D n γ hγ δ hδ
    act := ?_ }⟩
  intro h hh
  let E : BigIsometricExtension k P := { Q := P, big := U.big, i := AlgHom.id k P, iso := fun _ => rfl }
  obtain ⟨τY, σ, hτY, hdet, hσA, hσ0, hL, hst⟩ :=
    Y.T.act E h ⟨hh.1, fun x ⟨h', hx⟩ => hh.2 x ⟨h', hx⟩⟩
  obtain ⟨H, hH, -⟩ := Fr.act h τY σ hh hτY hdet hσA hσ0 (fun h' => by simpa [E] using hL h')
    (fun i => by simpa [E] using hst i)
  refine ⟨H, σ, hH, fun m δ hδ => ?_⟩
  obtain ⟨δ', hδ', hdd, Δ, Δ', h1, h2, h3⟩ :=
    exists_le_displacement_isIsometricExtension_comm Y Fr D hKj hw hOnly hΦ hηK hDC hDF hB hjac hh hH hδ.1
  exact ⟨δ', ⟨hδ', hdd.trans hδ.2⟩, Δ, Δ', h1, h2, h3⟩

end Desingularization.LogResolution.AnalyticFrames
