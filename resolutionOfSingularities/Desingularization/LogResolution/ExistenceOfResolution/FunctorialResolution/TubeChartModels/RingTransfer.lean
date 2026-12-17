import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.ClosedColors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubeRelations
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncCorrespondenceAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ringTransfer_of_hypotheses {V : Scheme.{u}} {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p} (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing χ) (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesAlgebraic R) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelHypothesesPoints R) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer R := by
  intro O _ _ _ Vp _ _ hAC hF1 P τP R₀ Rb₀ hc hu ht
  obtain ⟨hι, hιb, hft, hC, hCF, hCb, hCbF, hred, hπ, hπb, hS, hSb⟩ := hA
  obtain ⟨hRC, hMP⟩ := hB O Vp hAC hF1
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.sncCorrespondence_intLocalizationAtPrime Vp hF1 hAC R.GenericField R.SpecialField R.frameRank R.genericFrame R.specialFrame R.reduction R.doubleChart R.genericGenerators R.specialGenerators hι hιb hft hC hCF hCb hCbF
    hred hRC hπ hπb hS hSb hMP P τP R₀ Rb₀ hc hu ht, fun h1 hs => ?_⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.logCoordinatesOfMonomialGenerator_intLocalizationAtPrime Vp hF1 hAC R.GenericField R.SpecialField R.frameRank R.genericFrame R.specialFrame R.reduction R.doubleChart R.genericGenerators R.specialGenerators hι hιb hft hC hCF hCb hCbF
    hred hRC hπ hπb hS hSb hMP P τP R₀ Rb₀ hc hu ht h1 hs

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.existsChartModelRing_of (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRingExists.{u} p) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelPolynomial.{u} p) (h3 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelModelsExist.{u} p) (h4 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BaseModelPointsExist.{u} p)
    (h5 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TowerModelPointsExist.{u} p) (h6 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelDictionaryExists.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb _ H hZ
  obtain ⟨R, hA, hT⟩ := h1 s T Θ X J K W ν χ L γ tb Jb H hZ
  obtain ⟨i1, i2, MW, MY, hM⟩ := h3 s T Θ X J K W ν χ L γ tb Jb H hZ R hA hT
  exact ⟨R, i1, i2, MW, MY, hA, h2 s T Θ X J K W ν χ L γ tb Jb H hZ R hA hT, hT, hM,
    h4 s T Θ X J K W ν χ L γ tb Jb H hZ R MW MY hA hT hM, h5 s T Θ X J K W ν χ L γ tb Jb H hZ R MW MY hA hT hM,
    h6 s T Θ X J K W ν χ L γ tb Jb H hZ R MW MY hA hT hM⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.tubesTransferRegularParameters_of (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ExistsChartModelRing.{u} p) (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.TransferAlongChartModels.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.TubesTransferRegularParameters.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H O _ _ _ Vp hAC hF1 w y h
  haveI : IsOpenImmersion χ.c := H.2.2.2.2.2.2.1
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.mem_boundary_and_chart_of_tubeRelation (T := T) (Θ := Θ) H.2.2.2.2.2.1 (y := y) ⟨O, _, _, _, Vp, hAC, hF1, h⟩
  have hZ : ∃ x ∈ (X.π.support : Set X.V), x ∈ Set.range χ.c.base := by
    refine ⟨ν.base w, ?_, hm.2⟩
    have := hm.1
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this
  obtain ⟨R, _, _, MW, MY, hA, hB, hRT, hMT, hW, hY, hD⟩ := hM s T Θ X J K W ν χ L γ tb Jb H hZ
  exact hT s T Θ X J K W ν χ L γ tb Jb H hZ R MW MY hA hRT hMT hB hW hY hD (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ringTransfer_of_hypotheses R hA hB) O Vp hAC hF1 w y h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.boundaryPrincipalOnCharts_of (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.BoundaryPrincipalAtStalks.{u} p) (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.PrincipalStalkSpreads.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeExistence.BoundaryPrincipalOnCharts.{u} p := by
  intro s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  obtain ⟨d, U, hwU, g, hd, hN, hg, heq⟩ := hS s T Θ X J K W ν χ L γ tb Jb H w hw hwC
  obtain ⟨U', g', hw', hg', heq'⟩ := hP W (J.comap ν) U w hwU d g hN hg heq
  exact ⟨d, U', g', hd, hw', hg', heq'⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.RingTransfer
