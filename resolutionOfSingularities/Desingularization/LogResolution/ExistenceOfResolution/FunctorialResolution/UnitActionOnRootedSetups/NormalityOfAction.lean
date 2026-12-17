import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.UnitIdealNorm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.ActionHomogeneity
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CoactionConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.HomogeneityFromNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.ClosureOfImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionCoordinates
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.JetNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.NormalityOfAction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.firstTower_boundary {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hRun : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) : U.firstOpen.π = Er.boundaryIdeal.comap U.firstOpenToBase := by
  obtain ⟨-, -, hπ0, -, -, -, hT1, -, hMorD, -⟩ := hRun
  have hπ : U.firstOpen.π = Scheme.IdealSheafData.ofIdealTop (Ideal.span {U.firstOpenToBase.appTop Er.boundaryFunction}) := by
    rw [hMorD.1.2.1, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.tower_boundary_eq_comap hT1 κ.L le_rfl, hπ0, ← Scheme.IdealSheafData.comap_comp,
      ← Scheme.IdealSheafData.comap_comp, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RegularityAwayFromBoundary.comap_global_ideal_eq_map, Ideal.map_span,
      Set.image_singleton]
    rfl
  rw [hπ, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.principalIdealSheafComap]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.firstTower_ideal_eq {Tr : ∀ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.PrincipalizationRule.{u} p s} {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData κ Er}
    (hRun : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsTwoTowerConstructionViaJets Tr κ Er U) : (Er.idealSupParamPow κ.N).comap U.firstOpenToBase = (Er.paramPowIdeal κ.N).comap U.firstOpenToBase := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hrg, -⟩ := hRun
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerData.firstOpenToBase, Scheme.IdealSheafData.comap_comp]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.comap_eq_of_locally_eq U.ι _ _ fun x => (hrg (U.ι.base x)).1 ⟨x, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.action_normal_of (hJP : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.UnitActionTorsorExists.{u} p) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.ActionCompatibleWithBase.{u}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.CentreIdealNormsAgreeUnderAction.{u} p := by
  intro Tr κ E Er q t U hR cV hc hUp W hW
  have hπa := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.comap_action_eq_comap_proj_of_isHomogeneous cV hc _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.boundary_ideal_homogeneous Tr κ E Er q t U hR cV hc hUp) W hW
  obtain ⟨-, -, hUpOf, hκ, -, -, hRun⟩ := hR
  obtain ⟨Er1, act, pr, hact, hpr, hr0, hc1, hlift⟩ := hG E Er q t hUpOf
  obtain ⟨hT', hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.action_coordinate Er q U.firstOpenToBase cV hc hUp W hW
  obtain ⟨ρ', hρa, hρp⟩ := hlift (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W ≫ U.firstOpenToBase) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W ≫ U.firstOpenToBase) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.torusCoordinate W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.isUnit_torusCoordinate W)
    (hB p Er q U.firstOpenToBase cV hc hUp W hW) hT' hw
  have hπ1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.firstTower_boundary hRun
  have hIN := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.firstTower_ideal_eq hRun
  have hK12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsJetInvariantIdealPair Er κ.N κ.h (Er.c - 1) U.firstOpen U.firstOpenToBase U.Ka U.Kb :=
    hRun.2.2.2.2.2.2.2.2.2.2.1
  have hhN : κ.h + 3 ≤ κ.N := hκ.2.2.1
  have key : ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp → ∀ (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.multiplicativeGroupOver W) p) (j : χ.S →+* WittVector p O),
      χ.IsStrict (U.firstOpen.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W)) (fun m => (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W).base ⁻¹' U.firstOpen.B m) → _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j →
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (U.Ka.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (U.Ka.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W)) ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (U.Kb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (U.Kb.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W)) := by
    intro O _ _ _ Vp hAC hSF χ j hs hj
    have hπρ : U.firstOpen.π.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W) = Er1.boundaryIdeal.comap ρ' := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.boundary_comap_of_setup_morphism hpr, ← Scheme.IdealSheafData.comap_comp, hρp,
        Scheme.IdealSheafData.comap_comp, ← hπ1]
    obtain ⟨χ1, j1, hs1, hj1, hT1, hI⟩ :=
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.exists_adapted_image_point (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.exists_strict_chart p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.exists_adapted_strict_chart p) Er1 ρ' _ hπρ _ Vp hAC hSF χ hs j hj
    obtain ⟨a1, a2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.norm_jet act hact hr0 hc1 hJP hhN U.firstOpen U.firstOpenToBase hIN U.Ka U.Kb hK12 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.actionMorphism cV W)
      ρ' hρa _ hπa.symm _ Vp hAC hSF χ j hs hj χ1 j1 hs1 hj1 hT1 hI
    obtain ⟨b1, b2⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.norm_jet pr hpr hr0 hc1 hJP hhN U.firstOpen U.firstOpenToBase hIN U.Ka U.Kb hK12 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MultiplicativeGroupCoaction.projectionMorphism W) ρ' hρp _
      rfl _ Vp hAC hSF χ j hs hj χ1 j1 hs1 hj1 hT1 hI
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  exact ⟨fun O _ _ _ Vp hAC hSF χ j hs hj => (key O Vp hAC hSF χ j hs hj).1,
    fun O _ _ _ Vp hAC hSF χ j hs hj => (key O Vp hAC hSF χ j hs hj).2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitActionOnRootedSetups.NormalityOfAction
