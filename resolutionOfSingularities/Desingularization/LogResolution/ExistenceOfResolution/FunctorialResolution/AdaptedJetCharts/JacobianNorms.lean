import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.ExistenceOfAdaptedCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsByMatrix
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ExtendedIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.ImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.PointNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.JetInvariantPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.JetGeneration
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JacobianNorms
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.jacobian_norms_of_chart_independence_and_jet_norms {p : ℕ} [Fact p.Prime] (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p) (hAA : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JetNormsComputedByMatrix.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LocalJetInvariantIdealsExist.{u} p := by
  intro E N h hN hh s X ρ hOv x hx
  obtain ⟨U, M, n, AA, gv, τ, hxU, hP⟩ := hAA E N h hN hh s X ρ hOv x hx
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.quasiSeparatedSpace_windowData X
  refine ⟨U, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.jacobianMinorIdeal (E.c - 1) h AA τ), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.extendIdeal U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.borderedJacobianIdeal (E.c - 1) h N AA gv τ), hxU, ?_⟩
  intro O _ _ _ Vp hAC hSF χ' j' χ j hst hc' hc ha hI hU
  obtain ⟨χ₀, j₀, hst₀, hc₀, ha₀, hI₀, hUU, e1, e2⟩ := hP O Vp hAC hSF χ' j' hc' ⟨χ, j, hst, hc, hI⟩ hU
  have hC := hCI E.EE E.s E.boundaryIdeal E.colorDivisor (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetPullback.isColoredSncScheme E) E.I E.boundaryFunction rfl N h (E.c - 1) hh O Vp χ₀ χ j₀ j
    hst₀ hst hc₀ hc ha₀ ha (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.sameUntiltPoint_of_isImage hI₀ hI)
  obtain ⟨f1, f2⟩ := hC.2.1 hUU
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltIdealNorm_extendIdeal Vp U _ χ' j' hU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JacobianIdealNorms.untiltIdealNorm_extendIdeal Vp U _ χ' j' hU]
  exact ⟨e1.symm.trans (congrArg _ f1), e2.symm.trans (congrArg _ f2)⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.jacobian_norms_of_chart_independence {p : ℕ} [Fact p.Prime] (hCI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetInvariantsChartIndependent.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.LocalJetInvariantIdealsExist.{u} p :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.jacobian_norms_of_chart_independence_and_jet_norms hCI (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.jet_norms_by_matrix_of_adapted_charts _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.adapted_jet_charts_exist _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittJacobianRows.jet_generation)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedJetCharts.JacobianNorms
