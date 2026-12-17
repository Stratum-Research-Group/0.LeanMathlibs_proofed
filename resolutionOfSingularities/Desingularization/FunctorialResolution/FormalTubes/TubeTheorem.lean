import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.FormalTubes.CotangentAnnihilator
import Desingularization.FunctorialResolution.FormalTubes.NonZeroDivisors
import Desingularization.FunctorialResolution.FormalTubes.AdicApproximation.BlowupCharts
import Desingularization.FunctorialResolution.FormalTubes.CompletionModPower
import Desingularization.FunctorialResolution.FormalTubes.CompletionNoetherian
import Desingularization.FunctorialResolution.FormalTubes.NoetherianCharts.IntegralClosure
import Desingularization.FunctorialResolution.FormalTubes.PolynomialExtension.BlowupCharts
import Desingularization.FunctorialResolution.FormalTubes.ArcApproximationFromLemmas
import Desingularization.FunctorialResolution.FormalTubes.ArcApproximation.UniqueLift
import Desingularization.FunctorialResolution.FormalTubes.NewtonLift
import Desingularization.FunctorialResolution.FormalTubes.FittingJacobian.KaehlerMinors
import Desingularization.FunctorialResolution.FormalTubes.HahnNorm.Basic
import Desingularization.FunctorialResolution.FormalTubes.TaylorLifts
import Desingularization.FunctorialResolution.FormalTubes.AmbientChartConditions
import Desingularization.FunctorialResolution.FormalTubes.ParameterCompletion
import Desingularization.FunctorialResolution.FormalTubes.LiftOfGenerators.JacobianChart
import Desingularization.FunctorialResolution.FormalTubes.ChartProperties
import Desingularization.FunctorialResolution.FormalTubes.TaylorCharts.Divisibility
import Desingularization.FunctorialResolution.FormalTubes.CompletionLifts.ModPowerBijections
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.FormalTubes

def ForAllTubeData (P : ∀ {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A] {F : GenericallySmoothFamily k B},
    EtaleCoordinateChart F A → ℕ → ℕ → ℕ → Prop) : Prop :=
  ∀ (k B : Type u) [Field k] [PerfectField k] [CommRing B] [Algebra k B] (F : GenericallySmoothFamily k B) (h₃ : ℕ), AnnihilatesH1Cotangent F h₃ →
    ∀ (A : Type u) [CommRing A] [Algebra k A] (E : EtaleCoordinateChart F A) (M₄ M N : ℕ), AdmissibleExponents F.fittingExponent h₃ M₄ M N → P E M₄ M N

theorem tube_step_one_of_consts : ForAllTubeData.{u} @ArcApproximation.{u} := by
  intro k B _ _ _ _ F h₃ hh₃ A _ _ E M₄ M N hadm
  have hU : UniqueNearestFamilyArc.{u} :=
    unique_hahnSeries_point_lift_of_newton exists_unique_newton_lift
      fittingIdeal_kaehler_eq_jacobian_minors_mod_pow hahnNorm_properties
  exact arcApproximation_of_lemmas hU fittingIdeal_kaehler_eq_jacobian_minors_mod_pow
    hahnNorm_properties exists_unique_taylor_lift h₃ hh₃ E hadm

theorem tube_theorem_of_steps (hT3 : ForAllTubeData.{u} @AmbientChartCompletionComparison.{u}) (hT24 : ForAllTubeData.{u} @ArcLiftToFittingChart.{u}) : TubeTheorem.{u} := by
  unfold TubeTheorem
  refine ⟨fun k B _ _ _ F => exists_h1Cotangent_annihilator_exponent k B F, ?_⟩
  intro k B _ _ _ _ F h₃ hh₃ A _ _ E M₄ M N hadm
  have h3 := hT3 k B F h₃ hh₃ A E M₄ M N hadm
  have hNC : ∀ (g : Fin E.codim → A) (J : Fin E.codim ↪ Fin E.numCoords),
      IsNoetherianRing (E.ambientChartAt N M₄ M g J) ∧ IsNoetherianRing (E.fittingChartAt g J) :=
    fun g J => charts_isNoetherianRing k B F A E N M₄ M g J
  refine ⟨tube_step_one_of_consts k B F h₃ hh₃ A E M₄ M N hadm, h3, ?_,
    hT24 k B F h₃ hh₃ A E M₄ M N hadm⟩
  exact tube_step_four_of_step_three E M₄ M N h3 regularOverAdicApproximation
    regularOverPolynomialExtension adicCompletion_mod_pow_bijective hNC
    isNoetherianRing_adicCompletion_span_singleton

theorem tube_step_three_of_consts : ForAllTubeData.{u} @AmbientChartCompletionComparison.{u} := by
  intro k B _ _ _ _ F h₃ hh₃ A _ _ E M₄ M N hadm
  exact ambientChartCompletionComparison_of_lemmas parameterCompletion_properties
    completion_integrallyClosedAtParameter exists_unique_taylor_lift taylor_uniqueness
    jacobianChartLift fittingChartLift jacobianChartProperties fittingChartProperties
    fittingIdeal_le_jacobian_dets taylor_chart_divisibility exists_unique_newton_lift
    k B F h₃ hh₃ A E M₄ M N hadm

theorem tube_steps_two_four_of_consts : ForAllTubeData.{u} @ArcLiftToFittingChart.{u} := by
  intro k B _ _ _ _ F h₃ hh₃ A _ _ E M₄ M N hadm
  exact arcLiftToFittingChart_of_comparison E M₄ M N
    (tube_step_three_of_consts k B F h₃ hh₃ A E M₄ M N hadm)

theorem tube_theorem : TubeTheorem.{u} := by
  exact tube_theorem_of_steps tube_step_three_of_consts tube_steps_two_four_of_consts

end Desingularization.FunctorialResolution.FormalTubes
