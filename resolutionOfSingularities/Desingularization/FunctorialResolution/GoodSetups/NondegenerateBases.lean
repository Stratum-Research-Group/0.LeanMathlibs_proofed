import Desingularization.FunctorialResolution.CompositionOfNormalizedBlowups
import Desingularization.FunctorialResolution.GoodSetups.Conditions
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.NormalizationExistence.ExistenceAndUniqueness
import Desingularization.FunctorialResolution.NormalizedTower.ExistenceOfNormalizedBlowups
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.OfNormalization.NormalizedBlowupOfNormalization
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.NormalizedBlowupStage
import Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.Stages
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.TowerAppend.DenseExtensionality
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.NondegenerateBases
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.exists_nowhereDense_normalization_ideal (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ)
    (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) :
    ∃ 𝔞 : Ideal Γ(W.variety.X, ⊤), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsNormalizationOfTowerLevel R W 𝔞 ∧
      IsNowhereDense ((Scheme.IdealSheafData.ofIdealTop 𝔞).support : Set W.variety.X) ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsCanonicalIdeal W 𝔞 := by
  have hNE := _root_.Desingularization.FunctorialResolution.normalization_exists.{u}
  have hNU := _root_.Desingularization.FunctorialResolution.normalization_unique.{u}
  have hBE := _root_.Desingularization.FunctorialResolution.normalizedBlowup_exists_of_normalization_exists hNE
  have hlev : ∃ d : ℕ → ℕ, _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W j ≫ (R.tower W).p j) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d j) ∧
      IsNowhereDense ((_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d j).support : Set W.variety.X) := by
    cases j with
    | zero =>
      refine ⟨fun _ => 1, _root_.Desingularization.FunctorialResolution.NormalizedTower.isNormalizedBlowup_of_isNormalization (_root_.Desingularization.FunctorialResolution.TowerAppend.isBlowup_iso_top (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageZeroIso R W)) (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W 0), ?_⟩
      show IsNowhereDense (((⊤ : W.variety.X.IdealSheafData)).support : Set W.variety.X)
      simp
    | succ m =>
      obtain ⟨d, hd, hS⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.exists_isNormalizedBlowup_stage R hNE _root_.Desingularization.FunctorialResolution.normalizedBlowup_comp hBE hNU _root_.Desingularization.FunctorialResolution.normalizedBlowup_of_normalization (Nat.succ_pos m) W m
      exact ⟨d, hd, by rw [hS]; exact _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNowhereDense_nonNormalCrossingsLocus R (Nat.succ_pos m) W⟩
  obtain ⟨d, hd, hnd⟩ := hlev
  obtain ⟨hfin, hnor, U, hUd, hUi, hUp⟩ := _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.isNormalization_stageNormalizationMap R hNE W j
  have e : Scheme.IdealSheafData.ofIdealTop (Scheme.IdealSheafData.equivOfIsAffine (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d j)) =
      _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d j := Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply _
  refine ⟨Scheme.IdealSheafData.equivOfIsAffine (_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal R hNE W d j),
    ⟨_root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalization R hNE W j, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageNormalizationMap R hNE W j, hfin, hnor, ⟨U, hUd, hUi, hUp⟩, ?_⟩, ?_, ?_⟩
  · rw [e]; exact hd
  · rw [e]; exact hnd
  · intro Y hY b₁ b₂
    rw [← _root_.Desingularization.FunctorialResolution.NormalizedTower.equivOfIsAffine_comap, ← _root_.Desingularization.FunctorialResolution.NormalizedTower.equivOfIsAffine_comap, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_comap_smooth R hNE hNU b₁, _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.NormalizedTower.stageIdeal_comap_smooth R hNE hNU b₂]

end

end Desingularization.FunctorialResolution.GoodSetups.NondegenerateBases
