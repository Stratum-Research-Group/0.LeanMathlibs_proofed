import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ColonIdeals
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
section

open AddMonoidAlgebra

universe u

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal_flatBaseChange_eq_span : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealCommutesWithFlatBaseChange.{u} := by
  intro k K K' _ _ _ _ _ r R D φ B hR hN ψ hψ0 hfl x
  have hψ : ∀ y : R, ((ψ y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) :=
    fun y => (hψ0 y).trans (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq (r := r) φ (y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
  refine Iff.trans ?_ (iff_of_eq (congrArg (fun F => x ∈ Ideal.span (F '' {y : R | y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R}))
    (funext fun y => Subtype.ext (hψ0 y) : ⇑ψ = _)))
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      refine hz.elim fun f hf => hf.2.elim fun h' hh => ?_
      have hsp := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddElements_mem_span_image R D φ B hR ψ hψ f hf.1
      have hall : ∀ z ∈ Ideal.span (ψ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R), ∃ w ∈ Ideal.span (ψ '' {t : R | t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R}),
          (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = (z : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) * h' := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          refine hz.elim fun g hg => ?_
          rw [← hg.2]
          exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_span_traceIdeal_of_colon R D φ B hN ψ hψ hfl h' hh.1 g hg.1
        | zero => exact ⟨0, zero_mem _, by rw [Subalgebra.coe_zero, zero_mul]⟩
        | add z1 z2 _ _ h1 h2 =>
          refine h1.elim fun w1 hw1 => h2.elim fun w2 hw2 => ?_
          refine ⟨w1 + w2, add_mem hw1.1 hw2.1, ?_⟩
          rw [Subalgebra.coe_add, Subalgebra.coe_add, hw1.2, hw2.2, add_mul]
        | smul c z _ h =>
          refine h.elim fun w hw => ?_
          refine ⟨c * w, Ideal.mul_mem_left _ _ hw.1, ?_⟩
          rw [smul_eq_mul, Subalgebra.coe_mul, Subalgebra.coe_mul, hw.2, mul_assoc]
      refine (hall f hsp).elim fun w hw => ?_
      have : z = w := Subtype.ext (by rw [hw.2, hh.2])
      rw [this]
      exact hw.1
    | zero => exact zero_mem _
    | add _ _ _ _ h1 h2 => exact add_mem h1 h2
    | smul c _ _ h => exact Ideal.mul_mem_left _ c h
  · intro hx
    refine (Ideal.span_le.mpr ?_) hx
    intro z hz
    refine hz.elim fun t ht => ?_
    rw [← ht.2]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal R D φ B hR ψ hψ t ht.1

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealFlatBaseChange
