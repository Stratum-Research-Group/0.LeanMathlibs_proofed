import Desingularization.FunctorialResolution.ValuativeIdealOverlaps.BlowupChartClosure
import Desingularization.FunctorialResolution.ValuativeIdealBounds.AttainmentAfterLocalization
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.ValuativeIdealOverlaps

open Desingularization.FunctorialResolution.ChainConstruction Desingularization.FunctorialResolution.ValuativeIdealBounds

theorem idealLocalizes_of_boundedSetLocalizes (hL : Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundedSetLocalizes.{u}) : IdealLocalizes.{u} := by
  intro k _ _ _ p _ _ A K _ _ _ _ _ hfin hred 𝔠 IS Q q m _ S T6 hρ F ι Λ _ _ Ach ci cj hh J k₀ d s e hR hD hA hJ
    mc cc hspan hcc mn nnG hG hSC i l h hmem hnz f hf
  have hv : (f : K) ∈ valuationBoundedSet S Ach J d (adjoinInverse (secondChart (K := K) cc nnG i l) h) :=
    ⟨f.2, mem_boundedValuationIdeal.mp hf⟩
  exact hL k p A K hfin hred 𝔠 IS Q q m S T6 hρ F ι Λ Ach ci cj hh J k₀ d s e hR hD hA hJ
    mc cc hspan hcc mn nnG hG hSC i l h hmem hnz hv

theorem spansAgreeOnOverlaps_of_localizes (hL : Desingularization.FunctorialResolution.ValuativeIdealBounds.BoundedSetLocalizes.{u}) : SpansAgreeOnOverlaps.{u} := by
  exact spansAgreeOnOverlaps_of overlap_eq_localization (idealLocalizes_of_boundedSetLocalizes hL)

end Desingularization.FunctorialResolution.ValuativeIdealOverlaps
