import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.FunctionNormsOfLifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.PullbackOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ChartsOverCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.JetInvariantPullback
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isColoredSncScheme {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsColoredSncScheme p E.s E.boundaryIdeal E.colorDivisor := by
  have hcrs := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.isColoredSncScheme_rootedIdeal E
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.support_rootedIdeal_eq] at hcrs
  exact hcrs

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.jet_invariants_pullback {p : ℕ} [Fact p.Prime] (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p) (hEx : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsCompatibleChartOver.{u} p)
    (hOv : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsPullBackOverCharts.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsRootedSetupPullback.{u} p := by
  intro E E₁ f hf hr hc N h hN O _ _ _ Vp χ₁ j₁ χ j hs₁ hs hp₁ hp ha₁ ha hI
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.functionNorm_boundary_eq_of_isImage f hf Vp χ₁ j₁ χ j hI, ?_, ?_⟩
  all_goals
    obtain ⟨χ₁', j₁', hs', hp', ha', hsame, hov⟩ :=
      hEx E E₁ f hf hr O Vp χ₁ j₁ χ j hs₁ hs hp₁ hp ha₁ ha hI
    have hO := hOv E E₁ f hf hr hc N h hN O Vp χ₁' j₁' χ j hs' hs hp' hp ha' ha hov
    have hC := hCI E₁.EE E₁.s E₁.boundaryIdeal E₁.colorDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isColoredSncScheme E₁) E₁.I E₁.boundaryFunction rfl N h (E.c - 1) hN O Vp
      χ₁' χ₁ j₁' j₁ hs' hs₁ hp' hp₁ ha' ha₁ hsame
  · intro hU
    obtain ⟨hU', e1, e2⟩ := hO.1 hU
    obtain ⟨f1, f2⟩ := hC.2.1 hU'
    exact ⟨f1.symm.trans e1, f2.symm.trans e2⟩
  · intro hF
    obtain ⟨hF', e⟩ := hO.2 hF
    exact (hC.2.2 hF').symm.trans e

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.JetInvariantPullback
