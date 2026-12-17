import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.EvaluationAtMovedPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallDynamics.BallPointCompatibility
namespace ChartExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {N : ℕ}

theorem exists_evalMovedHom_eq_mul_evalAlgHom {B₀ R : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} (a : Fin N → Ω) (ev : B₀ →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (pg : MvPolynomial (Fin N) R)
    (h : ∀ d, ∃ g h : B₀, ‖ev h‖ = 1 ∧ ((pg.coeff d : R) : Ω) = ev g / ev h) :
    ∃ (e : B₀) (p : MvPolynomial (Fin N) B₀), ‖ev e‖ = 1 ∧ evalMovedHom ev a p = ev e * evalAlgHom R a pg := by
  classical
  choose g hd hh hgh using h
  set s := pg.support
  refine ⟨∏ d ∈ s, hd d, ∑ d ∈ s, monomial d (g d * ∏ d' ∈ s.erase d, hd d'), ?_, ?_⟩
  · rw [map_prod, norm_prod]; exact Finset.prod_eq_one fun d _ => hh d
  · rw [evalAlgHom_eq_sum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun d hds => ?_
    rw [evalMovedHom, eval₂Hom_monomial, Finsupp.prod]
    have h0 : ev (hd d) ≠ 0 := fun h0 => by
      have := hh d
      rw [h0, norm_zero] at this
      exact zero_ne_one this
    have e1 : ev (g d) = ((pg.coeff d : R) : Ω) * ev (hd d) := by rw [hgh d, div_mul_cancel₀ _ h0]
    have hp : ev (∏ d ∈ s, hd d) = ev (hd d) * ∏ d' ∈ s.erase d, ev (hd d') := by
      rw [map_prod, Finset.mul_prod_erase s (fun d' => ev (hd d')) hds]
    rw [hp]
    simp only [AlgHom.coe_toRingHom, RingHom.coe_coe, map_mul, map_prod, e1]
    ring

theorem norm_pow_sub_pow_lt_one {x y : Ω} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) (n : ℕ) : ‖x ^ n - y ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x ^ (n + 1) - y ^ (n + 1) = x * (x ^ n - y ^ n) + (x - y) * y ^ n := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hx) ih
    · rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hy)) h

theorem norm_prod_sub_prod_lt_one {ι : Type*} (s : Finset ι) (x y : ι → Ω) (hx : ∀ i ∈ s, ‖x i‖ ≤ 1) (hy : ∀ i ∈ s, ‖y i‖ ≤ 1)
    (h : ∀ i ∈ s, ‖x i - y i‖ < 1) : ‖∏ i ∈ s, x i - ∏ i ∈ s, y i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj]
    have e : x j * ∏ i ∈ s, x i - y j * ∏ i ∈ s, y i =
        x j * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x j - y j) * ∏ i ∈ s, y i := by ring
    rw [e]
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi)) (fun i hi => hy i (Finset.mem_insert_of_mem hi))
      (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hx j (Finset.mem_insert_self _ _))) ih'
    · rw [norm_mul, norm_prod]
      refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) ?_) (h j (Finset.mem_insert_self _ _))
      exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) fun i hi => hy i (Finset.mem_insert_of_mem hi)

theorem norm_evalMovedHom_sub_evalAlgHom_lt_one {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a a' : Fin N → Ω} (ha1 : ∀ i, ‖a i‖ = 1) (haa : ∀ i, ‖a' i - a i‖ < 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    (p : MvPolynomial (Fin N) B) : ‖evalMovedHom φ a' p - evalAlgHom B a p‖ < 1 := by
  have ha' : ∀ i, ‖a' i‖ = 1 := fun i => by
    rw [← ha1 i]; exact norm_eq_of_norm_sub_lt (by rw [ha1]; exact haa i)
  rw [evalMovedHom_eq_sum, evalAlgHom_eq_sum, ← Finset.sum_sub_distrib]
  refine norm_sum_lt_of_forall_lt _ _ one_pos fun d _ => ?_
  have e : φ (p.coeff d) * ∏ i ∈ d.support, a' i ^ d i - ((p.coeff d : B) : Ω) * ∏ i ∈ d.support, a i ^ d i =
      (φ (p.coeff d) - ((p.coeff d : B) : Ω)) * ∏ i ∈ d.support, a' i ^ d i +
        ((p.coeff d : B) : Ω) * (∏ i ∈ d.support, a' i ^ d i - ∏ i ∈ d.support, a i ^ d i) := by ring
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, norm_prod_pow_eq_one ha', mul_one]; exact hφ _
  · rw [norm_mul]
    refine lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB1 _ (p.coeff d).2)) ?_
    refine norm_prod_sub_prod_lt_one _ _ _ (fun i _ => by rw [norm_pow, ha']; simp) (fun i _ => by rw [norm_pow, ha1]; simp)
      fun i _ => norm_pow_sub_pow_lt_one (ha' i).le (ha1 i).le (haa i) _

theorem norm_evalMovedHom_eq_one_of_close {B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω} {a a' : Fin N → Ω} (ha1 : ∀ i, ‖a i‖ = 1) (haa : ∀ i, ‖a' i - a i‖ < 1)
    (hB1 : ∀ f ∈ B, ‖f‖ ≤ 1) (φ : B →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] Ω) (hφ : ∀ f : B, ‖φ f - f‖ < 1)
    {p : MvPolynomial (Fin N) B} (h : ‖evalAlgHom B a p‖ = 1) : ‖evalMovedHom φ a' p‖ = 1 := by
  rw [← h]; exact norm_eq_of_norm_sub_lt (by rw [h]; exact norm_evalMovedHom_sub_evalAlgHom_lt_one ha1 haa hB1 φ hφ p)

end
end ChartExtension
end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords
