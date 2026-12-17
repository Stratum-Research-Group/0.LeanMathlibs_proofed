import Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CoefficientMap
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
section
open AddMonoidAlgebra

universe u

variable {k K K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] {r : ℕ}

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (B : Set K') : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  Algebra.adjoin k ((fun b => AddMonoidAlgebra.single 0 b) '' B)

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_degree_zero (B : Set K') : ∀ n ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousOfDegree n 0 := by
  intro n hn
  induction hn using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, _, rfl⟩ := hx
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single 0 b
  | algebraMap c =>
    rw [AddMonoidAlgebra.coe_algebraMap]
    exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_single 0 _
  | add x y _ _ h1 h2 => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_add h1 h2
  | mul x y _ _ h1 h2 =>
    have h := _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.homogeneous_mul h1 h2
    rwa [add_zero] at h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra_le (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) ≤ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R :=
  Algebra.adjoin_mono Set.subset_union_right

noncomputable def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    Submodule (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) :=
  Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) (Set.range (fun x : R => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.coefficientMap φ (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)))

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan_mul_mem (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {x y : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r}
    (hx : x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) (hy : y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) : x * y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, rfl⟩ := hy
      rw [← map_mul]
      exact Submodule.subset_span ⟨a * b, by simp⟩
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ h1 h2 => rw [mul_add]; exact add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ c h
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ h1 h2 => rw [add_mul]; exact add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c h

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.one_mem_combinationSpan (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    (1 : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R :=
  Submodule.subset_span ⟨1, by simp⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.mem_combinationSpan (φ : K →+* K') (B : Set K') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeSubalgebra φ B R, z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R := by
  intro z hz
  induction hz using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · refine hx.elim fun a ha => ?_
      rw [← ha.2]
      show AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero a.coeff) ∈ _
      rw [_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.ofCoeff_mapRange_eq]
      exact Submodule.subset_span ⟨⟨a, ha.1⟩, rfl⟩
    · refine hx.elim fun b hb => ?_
      have hm : AddMonoidAlgebra.single 0 b ∈ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) :=
        Algebra.subset_adjoin ⟨b, hb.1, rfl⟩
      have h := Submodule.smul_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) (⟨_, hm⟩ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B)
        (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.one_mem_combinationSpan φ B R)
      rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
      rw [← hb.2]
      exact h
  | algebraMap c =>
    have h := Submodule.smul_mem (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan φ B R) (algebraMap k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.constantsSubalgebra (k := k) (r := r) B) c)
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.one_mem_combinationSpan φ B R)
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h
    exact h
  | add x y _ _ h1 h2 => exact add_mem h1 h2
  | mul x y _ _ h1 h2 => exact _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.combinationSpan_mul_mem φ B R h1 h2

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.CoefficientBaseChange.CombinationSpan
