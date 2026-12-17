import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LocalChartDatumOfPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.UnitInIdealExistence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.ComponentIdealPrincipal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.BlowupChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ChartDatumCover

theorem existsFiniteChartCover_of_existsLocalChartDatum (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hL : ExistsLocalChartDatum.{u} p) : ExistsFiniteChartCover.{u} p := by
  intro K _ _ _ h _ j0 MM JJ H
  obtain ⟨C0, hC0f, hC0P, hC0cov⟩ := exists_finite_chartDatum_cover_of_existsLocalChartDatum hL H
  refine ⟨⋃ c ∈ C0, (fun g => withGenerator c g) '' {g | g ∈ c.S ∧ g ≠ 0 ∧ IsUnitIn h.O g},
    hC0f.biUnion fun c hc => ((hC0P c hc).sfin.subset (by intro g hg; exact hg.1)).image _, ?_, ?_⟩
  · intro c' hc'
    simp only [Set.mem_iUnion, Set.mem_image] at hc'
    obtain ⟨c, hc, g, ⟨hgS, hg0, hgU⟩, rfl⟩ := hc'
    exact (hC0P c hc).isAdaptedChartDatum_withGenerator hgS hg0 hgU
  · intro e R' hR' hR'O hZ
    obtain ⟨R, hRW, j, hj, hj0, N, rfl, hR'N, hdom⟩ := hR'
    have hRO : R ≤ h.O := hdom.1.trans hR'O
    have hRZ : (1 : K) ∉ pullback h.F.X h.F.π R := fun h1 => hZ (pullback_subset_of_dominates hdom h1)
    obtain ⟨c, hc, hRc⟩ := hC0cov R hRW hRO hRZ
    obtain ⟨g, hgS, hg0, hgU, P, hP, huP, hπ, hspec, hd⟩ :=
      exists_generator_dominates_localizationAt_blowupChart H (hC0P c hc) e hRc hj hj0 hR'N hdom hR'O hZ
    exact ⟨withGenerator c g, Set.mem_biUnion hc ⟨g, ⟨hgS, hg0, hgU⟩, rfl⟩, P, hP, huP, hπ, hspec, hd⟩

theorem existsFiniteChartCover_of_principal_of_existsUnit (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hP : ComponentIdealPrincipal.{u} p) (hG : ExistsUnitInIdealAt.{u} p) : ExistsFiniteChartCover.{u} p :=
  existsFiniteChartCover_of_existsLocalChartDatum p (existsLocalChartDatum_of_componentIdealPrincipal hP hG)

theorem existsFiniteChartCover_of_componentIdealPrincipal (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] (hP : ComponentIdealPrincipal.{u} p) : ExistsFiniteChartCover.{u} p :=
  existsFiniteChartCover_of_principal_of_existsUnit p hP (existsUnitInIdealAt p)

theorem existsFiniteChartCover (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))] : ExistsFiniteChartCover.{u} p :=
  existsFiniteChartCover_of_componentIdealPrincipal p (componentIdealPrincipal p)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates
