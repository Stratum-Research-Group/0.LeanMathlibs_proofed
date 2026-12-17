import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.ValuationCharts.AlgebraicClosureAdjoin
import Desingularization.LogResolution.ValuationCharts.ProductCharts
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem multiplicativelyIndependentValues_cons {K : IntermediateField k Ω} {a : Ω} (ha : a ≠ 0) {r : ℕ} {x0 : Fin r → Ω}
    (hx0K : ∀ i, x0 i ∈ K) (hx0 : Desingularization.MultiplicativelyIndependentValues w x0) (h1 : ∀ n : ℕ, 0 < n → ∀ h ∈ K, w a ^ n ≠ w h) :
    Desingularization.MultiplicativelyIndependentValues w (Fin.cons a x0 : Fin (r + 1) → Ω) := by
  refine ⟨fun i => Fin.cases ha (fun j => hx0.1 j) i, fun c hc => ?_⟩
  rw [Fin.prod_univ_succ] at hc
  simp only [Fin.cons_zero, Fin.cons_succ] at hc
  set h : Ω := ∏ i, x0 i ^ c i.succ with hh
  have hhK : h ∈ K := prod_mem fun i _ => zpow_mem (hx0K i) _
  have hh0 : h ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0.1 i)
  have hwh : ∏ i, w (x0 i) ^ c i.succ = w h := by simp [hh, map_prod, map_zpow₀]
  rw [hwh] at hc
  have hc0 : c 0 = 0 := by
    rcases lt_trichotomy (c 0) 0 with hn | hn | hn
    · exfalso
      refine h1 (-c 0).toNat (by omega) h hhK ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg]
      have hwh0 : w h ≠ 0 := (Valuation.ne_zero_iff w).2 hh0
      rw [(mul_eq_one_iff_eq_inv₀ hwh0).1 hc, inv_inv]
    · exact hn
    · exfalso
      refine h1 (c 0).toNat (by omega) h⁻¹ (inv_mem hhK) ?_
      rw [← zpow_natCast, Int.toNat_of_nonneg hn.le, map_inv₀]
      have hwh0 : w h ≠ 0 := (Valuation.ne_zero_iff w).2 hh0
      exact (mul_eq_one_iff_eq_inv₀ hwh0).1 hc
  rw [hc0, zpow_zero, one_mul, ← hwh] at hc
  have := hx0.2 (fun i => c i.succ) hc
  funext i
  refine Fin.cases hc0 (fun j => ?_) i
  exact congrFun this j

end Desingularization.LogResolution.LocalUniformizationCharts.GaussExtensionResidues
