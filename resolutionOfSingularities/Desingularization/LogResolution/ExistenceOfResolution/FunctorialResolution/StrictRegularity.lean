import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.ClosedSubschemeGoodness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.BoundaryComplement
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TowerProperness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictRegularity
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.center_proper_regular_good {p : ℕ} [Fact p.Prime] {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p}
    {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er} (hb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerBaseHypotheses Tr κ Er U) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImageInRange.{u} p) (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.RegularAwayFromBoundary.{u} p)
    (hL : ∀ x : (U.T2.level κ.L').2.V, x ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) →
      x ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.HasAdaptedRegularParameters (U.T2.level κ.L').2.V (U.T2.level κ.L').2.B U.Ifff x) :
    IsProper (U.Ifff.subschemeι ≫ U.secondTowerToBase) ∧ (∀ z : U.Ifff.subscheme, IsRegularLocalRing (U.Ifff.subscheme.presheaf.stalk z)) ∧
    ∀ z : U.Ifff.subscheme, U.Ifff.subschemeι.base z ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt U.Ifff.subscheme (fun m => U.Ifff.subschemeι.base ⁻¹' (U.T2.level κ.L').2.B m)
        ((U.T2.level κ.L').2.π.comap U.Ifff.subschemeι) z := by
  have hgood : ∀ z : U.Ifff.subscheme,
      U.Ifff.subschemeι.base z ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V) →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt U.Ifff.subscheme (fun m => U.Ifff.subschemeι.base ⁻¹' (U.T2.level κ.L').2.B m)
        ((U.T2.level κ.L').2.π.comap U.Ifff.subschemeι) z := by
    intro z hz
    have hxI : U.Ifff.subschemeι.base z ∈ (U.Ifff.support : Set (U.T2.level κ.L').2.V) := by
      rw [← U.Ifff.range_subschemeι]; exact ⟨z, rfl⟩
    have hcrs := (U.T2.level κ.L').2.crs
    have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.windowData_noetherian (U.T2.level κ.L').2).1
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.isGoodAt_subscheme _ _ _ _ _ hcrs.2.2.2.2.2.2.2.2.1 (hcrs.2.2.2.2.2.2.2.2.2.2 _ hz)
      (hL _ hxI hz) z rfl
  refine ⟨?_, ?_, hgood⟩
  · have hI' := hI Tr κ Er U hb
    obtain ⟨hR, -, -, he0, -, -, -, -, -, hT1, hιo, -, -, -, hT2, -⟩ := hb
    have := hιo
    have := he0
    have : IsProper (U.T2.toBase κ.L') := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map hR hT2 κ.L' le_rfl
    have : IsProper (U.T1.toBase κ.L) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_tower_map hR hT1 κ.L le_rfl
    have : TopologicalSpace.NoetherianSpace U.firstOpen.V := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.windowData_noetherian U.firstOpen).2
    have hP := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.isProper_comp_of_closure (U.Ifff.subschemeι ≫ U.T2.toBase κ.L') U.ι
      (by rw [Category.assoc]; exact hI')
    have he : U.Ifff.subschemeι ≫ U.secondTowerToBase = ((U.Ifff.subschemeι ≫ U.T2.toBase κ.L') ≫ U.ι) ≫ (U.T1.toBase κ.L ≫ U.e0) := by
      simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.secondTowerToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstTowerToBase, Category.assoc]
    rw [he]
    infer_instance
  · intro z
    by_cases hz : U.Ifff.subschemeι.base z ∈ ((U.T2.level κ.L').2.π.support : Set (U.T2.level κ.L').2.V)
    · obtain ⟨h, -⟩ := hgood z hz
      exact h
    · exact hO Tr κ Er U hb z hz

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.strictRegularity_of_tower_and_local (p : ℕ) [Fact p.Prime] (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.AdaptedRegularParametersAtBoundary.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p := by
  intro Tr hR κ Er U hκ hr hexp hU
  have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U := ⟨hR, hκ, hr, hexp, hU⟩
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.center_proper_regular_good (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.twoTowerBaseHypotheses_of_twoTowerHypotheses h) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.closure_image_subset_range p hInv) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.regular_away_from_boundary p) (hL Tr κ Er U h)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StrictRegularity
