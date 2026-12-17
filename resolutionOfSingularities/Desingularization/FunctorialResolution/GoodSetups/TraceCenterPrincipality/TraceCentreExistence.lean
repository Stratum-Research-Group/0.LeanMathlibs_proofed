import Desingularization.FunctorialResolution.GoodSetups.BaseGoodness
import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.CentreIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
import Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsLocus
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.StageProperties
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceCentreExistence
open AlgebraicGeometry CategoryTheory Topology

universe u

section

variable {k : Type u} [Field k] {s j : ℕ}

private lemma interior_singularLocus_eq_empty [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : interior (R.unresolvedLocus W) = ∅ := by
  cases j with
  | zero => exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.interior_initialSingularImage_eq_empty _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s R W
  | succ m =>
    have h1 : R.unresolvedLocus W ⊆ _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.nonNormalCrossingsLocus W := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.unresolvedLocus_subset_nonNormalCrossings _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.normalCrossings_smooth_pullback_iff k p s (m + 1) R W
    have h2 := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNowhereDense_nonNormalCrossingsLocus R (Nat.succ_pos m) W
    exact Set.eq_empty_of_subset_empty ((interior_mono (h1.trans subset_closure)).trans h2.subset)

private lemma singularIdeal_ne_bot [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (hw : w ∈ R.unresolvedLocus W)
    (hIS : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W ≠ ⊥ := by
  intro hbot
  have hU := isAffineOpen_top W.variety.X
  have hsp : ∀ y : W.variety.X, w ⤳ y := by
    intro y
    have hle : (hU.primeIdealOf ⟨w, trivial⟩) ⤳ (hU.primeIdealOf ⟨y, trivial⟩) := by
      rw [← PrimeSpectrum.le_iff_specializes]
      show (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal ≤ _
      rw [← hIS, hbot]
      exact bot_le
    have h := hle.map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at h
  have hcl : IsClosed (R.unresolvedLocus W) := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.isClosed_singularImage k p s j R W
  have huniv : R.unresolvedLocus W = Set.univ :=
    Set.eq_univ_of_forall fun y => (hsp y).mem_closed hcl hw
  have := interior_singularLocus_eq_empty p R W
  rw [huniv, interior_univ] at this
  exact (Set.eq_empty_iff_forall_notMem.mp this) w trivial

private lemma ideal_ne_bot_of_nowhereDense (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (𝔞 : Ideal Γ(W.variety.X, ⊤)) [IsAffine W.variety.X] (w : W.variety.X)
    (hnd : IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X)) : 𝔞 ≠ ⊥ := by
  intro hbot
  have hsup : ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    rw [SetLike.mem_coe, _root_.AlgebraicGeometry.Scheme.IdealSheafData.mem_support_iff_ideal_le_primeIdealOf _ (isAffineOpen_top W.variety.X) trivial,
      _root_.AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal_top, hbot]
    exact bot_le
  rw [IsNowhereDense, hsup, closure_univ, interior_univ] at hnd
  exact (Set.eq_empty_iff_forall_notMem.mp hnd) w trivial

end

section

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_trace_center_of (hPush : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterChartBound.{u}) (hCan : _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterCanonical.{u}) (hIP : _root_.Desingularization.FunctorialResolution.GoodSetups.InputIdealLocallyPrincipalOffCenter.{u})
    (hIcl : _root_.Desingularization.FunctorialResolution.GoodSetups.IntegralClosureDetectedByCharts.{u}) : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseTraceCentre.{u} := by
  intro k _ _ p _ _ s j R W hW hdom w hgen hIS 𝔞 r cidx d 𝔡 hev hpush hnd hcan hcan𝔡 hemp
  haveI := hdom
  haveI : IsNoetherian W.variety.X := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerAppend.isNoetherian_variety W
  haveI : IsNoetherianRing Γ(W.variety.X, ⊤) := IsLocallyNoetherian.component_noetherian ⟨⊤, isAffineOpen_top W.variety.X⟩
  have hnorm : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 := by
    obtain ⟨N, ν, hfin, hnorN, hU, hNBl, -⟩ := hpush
    exact ⟨N, ν, hfin, hnorN, hU, hNBl⟩
  refine (hPush k p s j R W hW hdom 𝔞 hnorm hnd (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡).elim
    fun m hm => ?_
  have H := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_trace_center_of_regular_off_center 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 d m
    (_root_.Desingularization.FunctorialResolution.GoodSetups.traceCenterIdeal 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 m) (ideal_ne_bot_of_nowhereDense W 𝔞 w hnd)
    (singularIdeal_ne_bot p R W hW w hgen.1 hIS) (_root_.Desingularization.FunctorialResolution.GoodSetups.regular_off_center_of_pushed k p s j R W hW 𝔞 cidx d 𝔡 hpush)
    (fun f hf 𝔓 _ h => hIP k p s j R W hW 𝔞 hnorm f hf 𝔓 h) (_root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.traceCenterIdeal_map_chart _ _ _ 𝔡 m (hm m le_rfl)) hIcl
  exact ⟨_, H.1, H.2.1, H.2.2.1, H.2.2.2.1, H.2.2.2.2.1, H.2.2.2.2.2.1, H.2.2.2.2.2.2,
    hCan k p s j R W hW hdom 𝔞 hnorm hnd hcan 𝔡 hcan𝔡 m⟩

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceCentreExistence
