import Desingularization.FunctorialResolution.FormalTubes.ChartConditions
universe u

open Polynomial

namespace Desingularization.FunctorialResolution.FormalTubes

private lemma adjoin_mul_generator_eq {B L : Type*} [CommRing B] [CommRing L] [Algebra B L]
    (J : Ideal B) (p : B) (v : L) :
    Algebra.adjoin B {x : L | ∃ f ∈ J, x = algebraMap B L (f * p) * v} =
      Algebra.adjoin B {x : L | ∃ g ∈ Ideal.span {p} * J, x = algebraMap B L g * v} := by
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    rintro x ⟨f, hf, rfl⟩
    refine Algebra.subset_adjoin ⟨f * p, ?_, rfl⟩
    rw [mul_comm f p]
    exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self p) hf
  · refine Algebra.adjoin_le ?_
    rintro x ⟨g, hg, rfl⟩
    refine Submodule.mul_induction_on hg (fun a ha b hb => ?_) (fun a b ha hb => ?_)
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp ha
      have hgen : algebraMap B L (b * p) * v ∈
          Algebra.adjoin B {x : L | ∃ f ∈ J, x = algebraMap B L (f * p) * v} :=
        Algebra.subset_adjoin ⟨b, hb, rfl⟩
      have heq : algebraMap B L (c * p * b) * v = c • (algebraMap B L (b * p) * v) := by
        simp only [Algebra.smul_def, map_mul]
        ring
      rw [heq]
      exact Subalgebra.smul_mem _ hgen c
    · rw [map_add, add_mul]
      exact add_mem ha hb

private lemma restrictScalars_integralClosure_congr {B L : Type*} [CommRing B] [CommRing L]
    [Algebra B L] {S S' : Subalgebra B L} (h : S = S') :
    Subalgebra.restrictScalars B (integralClosure S L) =
      Subalgebra.restrictScalars B (integralClosure S' L) := by
  subst h
  rfl

theorem fittingChart_eq_normalizedBlowupChart : FittingChartEqNormalizedBlowup.{u} := by
  intro k B _ _ _ F A _ _ E δ
  unfold EtaleCoordinateChart.fittingChart GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra
  exact restrictScalars_integralClosure_congr (adjoin_mul_generator_eq _ _ _)

end Desingularization.FunctorialResolution.FormalTubes
