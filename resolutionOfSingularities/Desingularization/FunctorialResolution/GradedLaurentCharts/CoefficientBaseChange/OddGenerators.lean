import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
import Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.Components
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
section
open AddMonoidAlgebra

universe u

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddComponent_mem_span (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R, ∀ l : Fin r → ℤ, Odd (l D) →
      ∃ w ∈ Ideal.span (ψ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R), (w : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component z l := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    intro l hl
    obtain ⟨a, ha⟩ := hx
    have hc : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component (a : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) l ∈ R := hR _ a.2 l
    have ho : (⟨_, hc⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R := ⟨l, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.homogeneous_component _ l, hl⟩
    refine ⟨ψ ⟨_, hc⟩, Ideal.subset_span ⟨_, ho, rfl⟩, ?_⟩
    rw [← ha, hψ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.component_coefficientMap]
  | zero =>
    intro l _
    exact ⟨0, zero_mem _, by rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_zero]; rfl⟩
  | add x y _ _ h1 h2 =>
    intro l hl
    obtain ⟨w1, hw1⟩ := h1 l hl
    obtain ⟨w2, hw2⟩ := h2 l hl
    refine ⟨w1 + w2, add_mem hw1.1 hw2.1, ?_⟩
    rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_add, Subalgebra.coe_add, hw1.2, hw2.2]
  | smul c x _ h =>
    intro l hl
    obtain ⟨w, hw⟩ := h l hl
    refine ⟨w * ⟨c, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le φ B R c.2⟩, Ideal.mul_mem_right _ _ hw.1, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul, mul_comm (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) x, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.component_mul_homogeneous x (c : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) 0 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero B _ c.2),
      sub_zero, Subalgebra.coe_mul, hw.2]

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddElements_mem_span_image (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ f ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R), f ∈ Ideal.span (ψ '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R) := by
  intro f hf
  obtain ⟨l, hl⟩ := hf
  obtain ⟨w, hw⟩ := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddComponent_mem_span R D φ B hR ψ hψ _ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan φ B R _ f.2) l hl.2
  have hwf : w = f := Subtype.ext (by rw [hw.2, ← _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HomogeneousComponents.eq_component_of_homogeneous _ l hl.1])
  rw [← hwf]
  exact hw.1

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_oddElements (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K')
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, ψ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) := by
  intro g hg
  show _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.HasOddDegreeAt D _
  rw [hψ]
  exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddAt_coefficientMap φ hg

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.colon_of_oddGenerators (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r))
    (h' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) (hh : ∀ g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D R, h' * ((ψ g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) :
    ∀ g' ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R), h' * (g' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R := by
  intro g' hg'
  have hs := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.oddElements_mem_span_image R D φ B hR ψ hψ g' hg'
  clear hg'
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g, hg⟩ := hx
    rw [← hg.2]
    exact hh g hg.1
  | zero => rw [Subalgebra.coe_zero, mul_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [Subalgebra.coe_add, mul_add]; exact add_mem h1 h2
  | smul c x _ h =>
    rw [smul_eq_mul, Subalgebra.coe_mul, mul_left_comm]
    exact Subalgebra.mul_mem _ c.2 h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_traceIdeal (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K') (hR : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R)
    (ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) (hψ : ∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R, ψ t ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R) := by
  intro t ht
  induction ht using Submodule.span_induction with
  | mem x hx =>
    refine hx.elim fun f hf => hf.2.elim fun h hh => ?_
    refine Ideal.subset_span ⟨ψ f, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.map_mem_oddElements R D φ B ψ hψ f hf.1, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ h, ?_, ?_⟩
    · refine _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.colon_of_oddGenerators R D φ B hR ψ hψ _ fun g hg => ?_
      have hm : h * (g : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) ∈ R := hh.1 g hg
      rw [hψ, ← map_mul, ← hψ ⟨_, hm⟩]
      exact (ψ ⟨_, hm⟩).2
    · rw [hψ, hψ, hh.2, map_mul]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ h1 h2 => rw [map_add]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ h

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.OddGenerators
