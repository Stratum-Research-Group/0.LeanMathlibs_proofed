import Desingularization.SemistableReduction.CubeCharts.ProductCubeProperties
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_spanIn_eq_span {R O : Subalgebra k K} (hRO : R ≤ O) (I : Set K) :
    Submodule.span O (Desingularization.LogRegularModels.spanIn R I) = Submodule.span O I := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    unfold Desingularization.LogRegularModels.spanIn at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have e : (r • a : K) = (⟨(r : K), hRO r.2⟩ : O) • a := rfl
      rw [e]
      exact Submodule.smul_mem _ _ ha
  · apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx

theorem setOf_exists_mem_mul_eq_mul (T U : Set K) : {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} = T * U := by
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem span_mul_spanIn_eq_span_mul_span {R O : Subalgebra k K} (hRO : R ≤ O) (I J : Set K) :
    Submodule.span O {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn R I, ∃ b ∈ Desingularization.LogRegularModels.spanIn R J, f = a * b} =
      Submodule.span O I * Submodule.span O J := by
  rw [setOf_exists_mem_mul_eq_mul, ← Submodule.span_mul_span, span_spanIn_eq_span hRO, span_spanIn_eq_span hRO]

theorem span_setOf_mul_eq_span_mul_span (O : Subalgebra k K) (T U : Set K) :
    Submodule.span O {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} = Submodule.span O T * Submodule.span O U := by
  rw [setOf_exists_mem_mul_eq_mul, ← Submodule.span_mul_span]

theorem span_eq_span_of_integralClosureIdeal_eq (hI : IntegralClosureProperties k) {R O : Subalgebra k K} (hO : IsValuationSubalgebra O) (hRO : R ≤ O) {I T : Set K}
    (h : Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.integralClosureIdeal R T) : Submodule.span O I = Submodule.span O T := by
  have key : ∀ {I T : Set K}, Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.integralClosureIdeal R T → Submodule.span O I ≤ Submodule.span O T := by
    intro I T h
    rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Desingularization.LogRegularModels.integralClosureIdeal R T := by
      rw [← h]
      exact (hI.span (R := R) (I := I)).2.2.1 (Submodule.subset_span hx)
    exact (hI.val.1 hx') O hO hRO
  exact le_antisymm (key h) (key h.symm)

end

variable (k : Type u) [Field k]

theorem integralClosureIdeal_mul_eq (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (I J T U : Set K), IsPoint R →
    Desingularization.LogRegularModels.integralClosureIdeal R I = Desingularization.LogRegularModels.integralClosureIdeal R T → Desingularization.LogRegularModels.integralClosureIdeal R J = Desingularization.LogRegularModels.integralClosureIdeal R U →
    Desingularization.LogRegularModels.integralClosureIdeal R {f | ∃ a ∈ Desingularization.LogRegularModels.spanIn R I, ∃ b ∈ Desingularization.LogRegularModels.spanIn R J, f = a * b} = Desingularization.LogRegularModels.integralClosureIdeal R {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} := by
  intro K _ _ R I J T U _ hIT hJU
  ext f
  rw [hI.val, hI.val]
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
  show f ∈ ((Submodule.span O _ : Submodule O K) : Set K) ↔ f ∈ ((Submodule.span O _ : Submodule O K) : Set K)
  rw [span_mul_spanIn_eq_span_mul_span hRO, span_setOf_mul_eq_span_mul_span, span_eq_span_of_integralClosureIdeal_eq hI hO hRO hIT, span_eq_span_of_integralClosureIdeal_eq hI hO hRO hJU]

end Desingularization.SemistableReduction.CubeTranslations.IdealRadicals
