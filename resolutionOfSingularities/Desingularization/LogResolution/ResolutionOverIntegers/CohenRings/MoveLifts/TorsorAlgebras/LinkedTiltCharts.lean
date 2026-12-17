import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.MatchedLogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.LinkedChartFamilyOfMonoRigid
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.GradedExpansionData
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.RelativeUnitsAndSpans
universe u
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation MonicPolynomialsHaveRoots)
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.GoodCharts
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem tiltCharts_linked_of_exists (Vp : PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
    (hC : ExistsFiniteHomogeneousTiltChartCover Vp Λ kb) (hT : ExistsGradedExpansionDataOfKerLe Λ) (hA : ChartExponentEqTiltExponentOfVanishing Vp Λ kb) : ExistsGoodLinkedChartFamilyOfMonoRigid Vp Λ kb := by
  intro red mt t K₀ KV _ _ _ _ _ _ _ _ l FV TD ek F₀ N X' V hPr hH hExistsWittBase hsc hX hG hπ hp hN hAC hSF _ hbd hNC hRC
  obtain ⟨m, CD, hgood, hhom, hcov, hxa⟩ :=
    hC red t FV TD ek hH hp hsc (IsGoodChart red FV F₀ N X' V) (exists_isGoodChart_of_one_not_mem_pullback red FV F₀ N X' V hX hG hπ hNC)
  have hL : ∀ a, ∃ L : LinkedChart TD ek F₀ N X' V, L.doubleChart = CD a ∧ DenominatorHasWeightZero p L.tauData.toNaturalChartAtPoint ∧
      ∀ i ∈ L.doubleChart.zc.C.xs, ((L.doubleChart.zc.xA i : L.doubleChart.zc.A) : KV) ∈ nonUnitsIn L.doubleChart.R0 := by
    intro a
    obtain ⟨D, hm, hxs, hh, hk, hz, eS, hn, ht, hα, hAe, hσ, hxs'⟩ := hgood a
    obtain ⟨DT, hDT⟩ := hT K₀ KV p kb red t F₀ N X' V O Vp hExistsWittBase hN hAC hSF (CD a).R0 D hm hxs (hRC _ D hm) (hk (CD a).kap)
      (CD a).P.numUnmatched
    subst hDT
    exact ⟨⟨CD a, DT, eS, hn, ht, hα, hAe, hσ, hxs', matchedCoords_eq_logCoords_of_mem_nonUnitsIn (CD a) hz⟩, rfl, hh, hz⟩
  choose L hLCD hLH hLz using hL
  refine ⟨m, L, fun a => hLH a, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hLCD a]
    exact hhom a
  · intro a k hk
    rw [hA red t FV TD ek (L a).doubleChart hPr _ ((L a).doubleChart.P.μ ⟨k, hk⟩).2
      (hLz a _ ((L a).doubleChart.P.hJ ((L a).doubleChart.P.μ ⟨k, hk⟩).2))]
    congr 1
    simp [ProductDoubleChartOverData.componentLabel]
  · intro Rb hRb h1
    obtain ⟨a, ha⟩ := hcov Rb hRb h1
    exact ⟨a, hLCD a ▸ ha⟩
  · obtain ⟨R₀, hR₀, h1⟩ := hbd
    obtain ⟨D, -⟩ := hNC R₀ hR₀ h1
    refine TiltDictionary.card_tiltChart_pos_of_boundary CD (TiltDictionary.exists_one_not_mem_pullback_liftField TD (hX ▸ hR₀) ?_ (by rwa [pullback_boundaryIdeal_eq FV _ X' V hX hπ hR₀])) hxa
    rw [pullback_boundaryIdeal_eq FV _ X' V hX hπ hR₀, D.c.pi R₀ D.mem]
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact mul_mem c.2 (le_of_mem_spec D.mem (Subtype.property _))
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions
