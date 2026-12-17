import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.AdaptedCharts.AdaptedStrictCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.UntiltIdealNormBounds
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegrallyClosedPullback.SmoothPullback
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetIdealPair.AdaptedImagePoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalComaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.FirstStageInUnitBall
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealExistence.ExistenceOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.UnitIdealNorm
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.boundary_comap_of_setup_morphism {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {f' : Er'.EE ⟶ Er.EE} (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') :
    Er'.boundaryIdeal = Er.boundaryIdeal.comap f' := by
  obtain ⟨-, -, ⟨v, hv, hfv⟩, -⟩ := hf
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.principalIdealSheafComap Er'.EE Er.EE f' Er.boundaryFunction]
  show _ = Scheme.IdealSheafData.ofIdealTop (Ideal.span {f'.appTop (Er.T' ^ Er.r0 * Er.w)})
  rw [hfv, Ideal.span_singleton_mul_left_unit hv]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.idealSheaf_eq_of_locally_eq {X : Scheme.{u}} (A B : X.IdealSheafData)
    (h : ∀ x : X, ∃ W : X.affineOpens, x ∈ W.1 ∧ A.ideal W = B.ideal W) : A = B := by
  have e := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TwoTowerStability.comap_eq_of_locally_eq (𝟙 X) A B fun x => by
    obtain ⟨W, hx, hW⟩ := h x
    exact ⟨W, by simpa using hx, hW⟩
  rwa [Scheme.IdealSheafData.comap_id, Scheme.IdealSheafData.comap_id] at e

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.one_le_norm_of_unit_ideal (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) : (1 : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j ⊤ := by
  have hu1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) 1 = 1 := by
    simpa using _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_pow Vp hj.2 1 0
  have hmem : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) 1 ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((⊤ : V.IdealSheafData).comap χ.c) := by
    rw [Scheme.IdealSheafData.comap_top]
    exact ⟨1, by simp [Scheme.IdealSheafData.ideal_top], map_one _⟩
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IdealNormPullback.untiltNorm_le_untiltIdealNorm Vp χ j ⊤ hmem
  rwa [map_one, hu1, NNReal.coe_one] at this

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntegralClosurePullback.UnitIdealNorm
