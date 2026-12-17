import Desingularization.SemistableReduction.ValuedFields.LocalUniformizationComposition.MonomialChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace DerivationExtension
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {w : Valuation Ω ℝ≥0}

theorem isSeparable_of_root {F E : Type*} [Field F] [Field E] [Algebra F E] (q : F[X]) (a : E)
    (h0 : aeval a q = 0) (h1 : aeval a (derivative q) ≠ 0) : IsSeparable F a := by
  have hq : q ≠ 0 := by
    rintro rfl
    simp at h1
  have hint : IsIntegral F a := IsAlgebraic.isIntegral (⟨q, hq, h0⟩ : IsAlgebraic F a)
  obtain ⟨r, hr⟩ := minpoly.dvd F a h0
  have hd : aeval a (derivative (minpoly F a)) ≠ 0 := by
    intro h
    apply h1
    rw [hr, derivative_mul]
    simp [h, minpoly.aeval]
  exact (separable_iff_derivative_ne_zero (minpoly.irreducible hint)).2
    (fun h => hd (by simp [h]))

theorem adjoin_le {S : Set Ω} (F : IntermediateField k Ω) (hS : S ⊆ F) :
    ∀ x ∈ Algebra.adjoin (valuationRing k w) S, x ∈ F := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hS h
  | algebraMap c => exact F.algebraMap_mem (c : k)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable {K : IntermediateField k Ω}

theorem x_ne_zero (C : LocalUniformization.MonomialChart w K) (i : Fin C.r) : C.x i ≠ 0 := by
  intro h
  have e := C.prod_eq
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at e
  exact C.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 e.symm)

theorem t_mem (C : LocalUniformization.MonomialChart w K) (j : C.Index) : C.parameter j ∈ C.R := by
  rcases j with j | j | j
  · exact (C.x_mem j).1
  · exact (C.y_mem j).1
  · exact C.W_mem j

end

end DerivationExtension
end Desingularization.SemistableReduction.RegularModels.ValuationCharts
