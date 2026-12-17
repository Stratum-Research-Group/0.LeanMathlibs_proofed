import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PrimitiveHenselRoot
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
namespace PrimitiveHenselRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isSeparable_of_simple_root {F : Type*} [Field F] [Algebra F Ω] {G : Polynomial Ω} (hm : G.Monic)
    (hc : ∀ i, G.coeff i ∈ Set.range (algebraMap F Ω)) {θ : Ω} (h0 : G.eval θ = 0)
    (hd : (derivative G).eval θ ≠ 0) : IsSeparable F θ := by
  have hl : G ∈ Polynomial.lifts (algebraMap F Ω) := (lifts_iff_coeff_lifts G).2 hc
  obtain ⟨Q, hQ, -, hQm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hm
  have hint : IsIntegral F θ := ⟨Q, hQm, by rw [← eval_map, hQ]; exact h0⟩
  obtain ⟨H, hH⟩ := minpoly.dvd F θ (p := Q) (by rw [aeval_def, ← eval_map, hQ]; exact h0)
  rw [IsSeparable, Polynomial.separable_iff_derivative_ne_zero (minpoly.irreducible hint)]
  intro hd'
  apply hd
  rw [← hQ, derivative_map, eval_map, ← aeval_def, hH, derivative_mul, hd', zero_mul, zero_add, map_mul,
    minpoly.aeval, zero_mul]

theorem algHom_eval_eq_of_coeff_mem_of_apply_coeff_eq {K : IntermediateField k Ω} {M : IntermediateField K Ω} (ρ : M →ₐ[K] Ω)
    {P : Polynomial Ω} (hP : ∀ i, ∃ h : P.coeff i ∈ M, ρ ⟨_, h⟩ = P.coeff i) (x y : M)
    (hy : (y : Ω) = P.eval (x : Ω)) : ρ y = P.eval (ρ x) := by
  choose hM hfix using hP
  have hy' : y = ∑ i ∈ Finset.range (P.natDegree + 1), (⟨P.coeff i, hM i⟩ : M) * x ^ i := by
    apply Subtype.ext; rw [hy, eval_eq_sum_range]; simp
  rw [hy', map_sum, eval_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, hfix]

theorem exists_common_denominator_valuation_eq_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) Ω} (c : ℕ → Ω) (n : ℕ) (hc : ∀ i, c i ∈ localizationAtCenterSubalgebra w B)
    (hz : ∀ i, n < i → c i = 0) : ∃ H ∈ B, w H = 1 ∧ ∀ i, H * c i ∈ B := by
  classical
  have h : ∀ i, ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ c i = g / h := fun i => hc i
  choose g hg d hd hd1 hgd using h
  refine ⟨∏ i ∈ Finset.range (n + 1), d i, prod_mem fun i _ => hd i,
    by rw [map_prod]; exact Finset.prod_eq_one fun i _ => hd1 i, fun i => ?_⟩
  by_cases hi : i ∈ Finset.range (n + 1)
  · rw [← Finset.mul_prod_erase _ _ hi, hgd i]
    have hd0 : d i ≠ 0 := by
      intro h0
      have := hd1 i
      rw [h0, map_zero] at this
      exact zero_ne_one this
    have : (d i * ∏ j ∈ (Finset.range (n + 1)).erase i, d j) * (g i / d i) =
        g i * ∏ j ∈ (Finset.range (n + 1)).erase i, d j := by field_simp
    rw [this]; exact mul_mem (hg i) (prod_mem fun j _ => hd j)
  · rw [hz i (by simp at hi; omega), mul_zero]; exact zero_mem _

theorem isIntegral_of_monic_root {K : IntermediateField k Ω} (C : ValuationChart w K) {P : Polynomial Ω} (hm : P.Monic)
    (hc : ∀ i, IsIntegral C.R (P.coeff i)) {x : Ω} (hx : P.eval x = 0) : IsIntegral C.R x := by
  have hl : P ∈ lifts (algebraMap (integralClosure C.R Ω) Ω) :=
    (lifts_iff_coeff_lifts P).2 fun n => ⟨⟨P.coeff n, (mem_integralClosure_iff _ _).2 (hc n)⟩, rfl⟩
  obtain ⟨Q, hQ, -, hQm⟩ := lifts_and_natDegree_eq_and_monic hl hm
  exact isIntegral_trans (A := integralClosure C.R Ω) x ⟨Q, hQm, by rw [← eval_map, hQ]; exact hx⟩

theorem isIntegral_eval_of_isIntegral_coeff {K : IntermediateField k Ω} (C : ValuationChart w K) {P : Polynomial Ω}
    (hc : ∀ i, IsIntegral C.R (P.coeff i)) {x : Ω} (hx : IsIntegral C.R x) : IsIntegral C.R (P.eval x) := by
  set I := (integralClosure C.R Ω).restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) with hI
  have hmem : ∀ y, y ∈ I ↔ IsIntegral C.R y := fun y => mem_integralClosure_iff _ _
  rw [← hmem]
  exact eval_mem_of_coeff_mem (fun i => (hmem _).2 (hc i)) ((hmem _).2 hx)

theorem isIntegral_of_mem {K : IntermediateField k Ω} (C : ValuationChart w K) {x : Ω} (hx : x ∈ C.R) :
    IsIntegral C.R x := isIntegral_algebraMap (R := C.R) (x := (⟨x, hx⟩ : C.R))

end PrimitiveHenselRoot
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
