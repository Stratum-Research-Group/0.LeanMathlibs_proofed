import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.GeometricClosureSystem
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.AlgebraicClosureMatroidImage
import Desingularization.SemistableReduction.ValuedFields.HahnSeriesFields.TensorProductDomain
import Mathlib
open Algebra Set Pointwise

namespace Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid

universe u v
variable {κ₀ : Type u} {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]

noncomputable def closureField (κ₀ : Type u) {κ : Type v} [Field κ₀] [Field κ] [Algebra κ₀ κ]
    (A : Set κ) : IntermediateField κ₀ κ :=
  (closureAlgebra κ₀ A).toIntermediateField fun x hx => by
    rw [← SetLike.mem_coe, coe_algebraicClosureSubalgebra, mem_algebraicClosure_iff] at hx ⊢
    exact hx.inv

theorem coe_algebraicClosureField (A : Set κ) : (closureField κ₀ A : Set κ) = (matrixRing κ₀ κ).closure A := coe_algebraicClosureSubalgebra A

theorem algebraicClosure_range (A : Set κ) : range (algebraMap (closureField κ₀ A) κ) = (matrixRing κ₀ κ).closure A :=
  Subtype.range_coe.trans (coe_algebraicClosureField A)

theorem closure_eq_algebraicClosure (A s : Set κ) :
    (matrixRing (closureField κ₀ A) κ).closure s = (matrixRing κ₀ κ).closure (A ∪ s) := by
  rw [closure_of_isBase (K := κ₀), algebraicClosure_range, Matroid.closure_union_closure_left_eq]

instance instIsAlgClosedClosureField [IsAlgClosed κ] (A : Set κ) : IsAlgClosed (closureField κ₀ A) := by
  refine IsAlgClosed.of_exists_root _ fun p _ hp => ?_
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_aeval_eq_zero κ p
    (Polynomial.degree_pos_of_irreducible hp).ne'
  have h1 : IsAlgebraic (closureField κ₀ A) x := ⟨p, hp.ne_zero, hx⟩
  have h2 : x ∈ (matrixRing (closureField κ₀ A) κ).closure ∅ :=
    mem_algebraicClosure_iff.mpr (h1.extendScalars (algebraMap (closureField κ₀ A) _).injective)
  rw [closure_eq_algebraicClosure, union_empty, ← coe_algebraicClosureField] at h2
  refine ⟨⟨x, h2⟩, (algebraMap (closureField κ₀ A) κ).injective ?_⟩
  rw [map_zero, ← hx, ← Polynomial.coe_aeval_eq_eval, ← Polynomial.aeval_algebraMap_apply]
  rfl

end Desingularization.SemistableReduction.RegularModels.GeometricFields.AlgebraicMatroid
