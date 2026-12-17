import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ValuationChart
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

namespace PartialDerivations
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

section
variable {w : Valuation Ω ℝ≥0}

theorem isSeparable_of_aeval_eq_zero_of_aeval_derivative_ne_zero {F E : Type*} [Field F] [Field E] [Algebra F E] (q : F[X]) (a : E)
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

theorem mem_intermediateField_of_mem_adjoin {S : Set Ω} (F : IntermediateField k Ω) (hS : S ⊆ F) :
    ∀ x ∈ Algebra.adjoin (groundValuationRing k w) S, x ∈ F := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x h => exact hS h
  | algebraMap c => exact F.algebraMap_mem (c : k)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable {K : IntermediateField k Ω}

theorem boundaryCoord_ne_zero (C : ValuationChartsAndHenselization.ValuationChart w K) (i : Fin C.r) : C.x i ≠ 0 := by
  intro h
  have e := C.prod_eq
  rw [Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero] at e
  exact C.pi_ne ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 e.symm)

theorem coord_mem_ring (C : ValuationChartsAndHenselization.ValuationChart w K) (j : C.CoordinateIndex) : C.coord j ∈ C.R := by
  rcases j with j | j | j
  · exact (C.x_mem j).1
  · exact (C.y_mem j).1
  · exact C.W_mem j

end

end PartialDerivations
end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
