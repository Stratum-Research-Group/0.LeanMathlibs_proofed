import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.InitialTowerRule.InitialTowerRule
import Desingularization.FunctorialResolution.PositiveCharacteristic.NonNormalCrossingsLocus
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsLocusOpen
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalCrossingsSmoothPullback
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.HironakaResolution.Schemes.IdealSheafData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.SecondCentre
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

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.basePolynomialIdealExists_of_goodOff (hGB : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterOfPushed.{u}) (hGT : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterMulPrincipal.{u}) (hT : _root_.Desingularization.FunctorialResolution.GoodSetups.BaseTraceCentre.{u}) :
    _root_.Desingularization.FunctorialResolution.GoodSetups.BasePolynomialIdealExists.{u} := by
  intro k _ _ p _ _ s j R W hW hdom w hgen hIS 𝔞 r cidx d 𝔡 hev hpush hnd hcan hcan𝔡 hemp
  obtain ⟨𝔧, h𝔧0, h𝔧off, hP𝔞, hPS, hPI, hPD, hsand, hcan𝔧⟩ :=
    hT k p s j R W hW hdom w hgen hIS 𝔞 cidx d 𝔡 hev hpush hnd hcan hcan𝔡 hemp
  have hgo := hGB k p s j R W hW 𝔞 cidx d 𝔡 hpush
  have hgo' := @hGT Γ(W.variety.X, ⊤) _ hdom r 𝔞 𝔧 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) 𝔡 d hgo h𝔧off
  have hnz : ∀ I : Ideal Γ(W.variety.X, ⊤), I ≠ ⊥ → ∃ x ∈ I, x ∈ nonZeroDivisors Γ(W.variety.X, ⊤) := by
    intro I hI
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨x, hx, mem_nonZeroDivisors_of_ne_zero hx0⟩
  obtain ⟨a, ha, ha0⟩ := hnz 𝔞 (ideal_ne_bot_of_nowhereDense W 𝔞 w hnd)
  obtain ⟨y, hy, hy0⟩ := h𝔧0
  refine ⟨𝔞 * 𝔧, ⟨⟨𝔧, rfl⟩, hev, hgo', hP𝔞, hPS, hPI, hPD, ⟨a, ha, ha0⟩,
    ⟨a * y, Ideal.mul_mem_mul ha hy, Submonoid.mul_mem _ ha0 hy0⟩,
    hnz _ (singularIdeal_ne_bot p R W hW w hgen.1 hIS), hsand⟩, ?_⟩
  intro Y hY b₁ b₂
  rw [Ideal.map_mul, Ideal.map_mul, hcan Y hY b₁ b₂, hcan𝔧 Y hY b₁ b₂]

end

end Desingularization.FunctorialResolution.GoodSetups.SecondCentre
