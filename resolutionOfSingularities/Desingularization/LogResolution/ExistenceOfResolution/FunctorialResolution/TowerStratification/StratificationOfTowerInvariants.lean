import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.StratificationData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LocalStandardForm.PurityAndTransverseElements
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.ChoiceOrDefault
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.EqualityOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SaturatingMultipliers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.TransverseParameterConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTowerSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.StratificationOfTowerInvariants
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.rootOrder_stage_eq {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {s0 : ℕ} {X0 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s0} {T : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTower X0} {I : X0.V.IdealSheafData}
    {L : ℕ} {Θ : ℕ → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowConstants} {D : ℕ → ℕ} {J K : ∀ j, (T.level j).2.V.IdealSheafData}
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsBlowupTower Tr T I L Θ D J K) : ∀ j ≤ L, (T.level j).2.r0 = X0.r0
  | 0, _ => rfl
  | j + 1, hj => (hT j (by omega)).2.2.2.2.2.2.2.2.1.trans (rootOrder_stage_eq hT j (by omega))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.isOver_of_twoTowerHypotheses {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hH : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.TwoTowerHypotheses Tr κ Er U) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataOverRootedSetup Er κ.N U.firstOpen U.firstOpenToBase := by
  obtain ⟨-, -, -, -, hU⟩ := hH
  obtain ⟨-, hs, hπ, hTm, -, -, hT1, -, hMor, hrange, -, -, -, -⟩ := hU
  obtain ⟨⟨-, hMπ, -⟩, hMTm, -, hMstr⟩ := hMor
  have hst := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedRunExistence.stage_eq_comap_of_isBlowupTower Tr hT1 κ.L le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (U.ι ≫ U.T1.toBase κ.L ≫ U.e0) ≫ Er.s = U.firstOpen.str
    rw [Category.assoc, Category.assoc, hs, hst.2.2, hMstr]
  · rw [hMπ, hst.1, hπ, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
    rfl
  · rw [hMTm, hst.2.1, hTm, ← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, Category.assoc]
    rfl
  · have hloc : ((Er.idealSupParamPow κ.N).comap U.firstTowerToBase).comap U.ι = ((Er.paramPowIdeal κ.N).comap U.firstTowerToBase).comap U.ι :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.comap_eq_of_locally_eq U.ι _ _ (fun x => by
        obtain ⟨W, hxW, hW⟩ := (hrange (U.ι.base x)).1 ⟨x, rfl⟩
        exact ⟨W, hxW, hW⟩)
    have e1 : (Er.idealSupParamPow κ.N).comap U.firstOpenToBase = (Er.paramPowIdeal κ.N).comap U.firstOpenToBase := by
      change (Er.idealSupParamPow κ.N).comap (U.ι ≫ U.firstTowerToBase) = (Er.paramPowIdeal κ.N).comap (U.ι ≫ U.firstTowerToBase)
      rw [Scheme.IdealSheafData.comap_comp, Scheme.IdealSheafData.comap_comp]
      exact hloc
    exact (Scheme.IdealSheafData.comap_mono U.firstOpenToBase (le_sup_left : Er.I ≤ Er.idealSupParamPow κ.N)).trans (le_of_eq e1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.second_tower_comap_isEffectiveCartier (p : ℕ) [Fact p.Prime] (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (hKB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.SecondTowerComapIsEffectiveCartier.{u} p := by
  intro Tr κ Er U hH
  have hover := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.isOver_of_twoTowerHypotheses hH
  obtain ⟨hR, hκ, -, -, hU⟩ := hH
  obtain ⟨-, -, -, -, hr0, -, hT1, -, hMor, -, hK12, hI2, hT2, -⟩ := hU
  have hN : κ.h + 3 ≤ κ.N := hκ.2.2.1
  have hB := hKB Er κ.N κ.h (by omega) hN _ U.firstOpen U.firstOpenToBase hover U.Ka U.Kb hK12
  have hM : ∀ W : U.firstOpen.V.affineOpens, U.firstOpen.π.ideal W ^ (κ.N + 2 * κ.h + 2) ≤ U.I2.ideal W := by
    intro W
    rw [hI2 W]
    exact hB W
  have hr : U.firstOpen.r0 = κ.r0 := by
    rw [hMor.2.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.rootOrder_stage_eq hT1 κ.L le_rfl, hr0]
  exact hInv Tr hR _ U.firstOpen U.I2 _ hM κ.L' κ.Θ2 κ.D2 U.T2 U.J2 U.K2 hT2 (by rw [hr]; exact hκ.2.2.2.2.1)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.stratification_of_tower_invariants (p : ℕ) [Fact p.Prime] (hInv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowTowerComapIsEffectiveCartier.{u} p) (hKB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantIdealPairBound.{u} p)
    (hP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.ExistsSaturatedTransverseParameters.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DifferentialStratification.IndependentCotangentsOnSupport.{u} p := by
  intro Tr κ Er U hH x hx hz
  obtain ⟨e, hS, S, hS1, hS2, φ, hφ, hkill, hli⟩ := hP Tr κ Er U hH (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.second_tower_comap_isEffectiveCartier p hInv hKB Tr κ Er U hH) x hx hz
  have hsat := hH.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨e, fun i => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.inStalk_of_hasSaturatingMultiplier _ _ _ hsat x e hS i, fun m z σ hcol => ⟨S, hS1, hS2, φ, hφ, fun n => ?_, hli⟩⟩
  exact hkill n.1 n.2 _ (fun x' h hx' => (hcol.2.2.2 n x' h).1 hx')

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStratification.StratificationOfTowerInvariants
