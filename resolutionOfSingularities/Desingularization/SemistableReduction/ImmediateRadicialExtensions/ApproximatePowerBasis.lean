import Desingularization.SemistableReduction.ImmediateRadicialExtensions.MonicRootBounds
open Polynomial

universe u
namespace Desingularization.SemistableReduction.AlgClosedValuedFields
namespace PowerSpanApproximation

variable {M : Type u} [NormedField M] [IsUltrametricDist M]

theorem eval_eq_pow_natDegree_add_sum_of_monic {g : M[X]} (hg : g.Monic) (θ : M) :
    g.eval θ = θ ^ g.natDegree + ∑ i : Fin g.natDegree, g.coeff i * θ ^ (i : ℕ) := by
  conv_lhs => rw [hg.as_sum]
  rw [eval_add, eval_pow, eval_X, eval_finsetSum,
    ← Fin.sum_univ_eq_sum_range (fun i => eval θ (C (g.coeff i) * X ^ i)) g.natDegree]
  simp

theorem norm_le_one_and_exists_approx_power_basis (E : Subfield M) {θ : M} {g : M[X]} (hg : g.Monic) (hgI : HasSmallCoeffsIn E 1 g)
    (hgθ : g.eval θ = 0) (hg' : ‖(derivative g).eval θ‖ = 1) :
    ‖θ‖ ≤ 1 ∧ ∃ r : ℕ, 0 < r ∧
      (∀ b : Fin r → M, (∀ i, b i ∈ E) → ∀ i, ‖b i‖ ≤ ‖∑ j, b j * θ ^ (j : ℕ)‖) ∧
      ∀ ε : ℝ, 0 < ε → ∃ b : Fin r → M, (∀ i, b i ∈ E) ∧
        ‖θ ^ r - ∑ j, b j * θ ^ (j : ℕ)‖ < ε := by
  classical
  have hθ : ‖θ‖ ≤ 1 := norm_le_one_of_monic_of_eval_eq_zero hg (fun i => (hgI i).2) hgθ
  refine ⟨hθ, ?_⟩
  have hgood : ∃ n, HasSmallIntegralMonicValue E θ n :=
    ⟨g.natDegree, fun i => g.coeff i, fun i => hgI i, by
      rw [← eval_eq_pow_natDegree_add_sum_of_monic hg, hgθ, norm_zero]; exact zero_lt_one⟩
  set r := Nat.find hgood with hrd
  have hr : HasSmallIntegralMonicValue E θ r := Nat.find_spec hgood
  have hmin : ∀ m < r, ¬ HasSmallIntegralMonicValue E θ m := fun m => Nat.find_min hgood
  have hpos : 0 < r := Nat.pos_of_ne_zero fun h => not_hasSmallIntegralMonicValue_zero (h ▸ hr)
  have hon := norm_le_norm_sum_pow_of_minimal hθ hmin r le_rfl
  have hon' : ∀ f : M[X], f.natDegree < r → (∀ i, f.coeff i ∈ E) →
      ∀ i, ‖f.coeff i‖ ≤ ‖f.eval θ‖ := fun f hf hfE => norm_coeff_le_norm_eval hon hf hfE
  refine ⟨r, hpos, hon, ?_⟩
  obtain ⟨c₀, hc₀, hc₀'⟩ := hr
  set g₀ : M[X] := X ^ r + ∑ i : Fin r, C (c₀ i) * X ^ (i : ℕ) with hg₀d
  have hdeg : (∑ i : Fin r, C (c₀ i) * X ^ (i : ℕ)).degree < (X ^ r : M[X]).degree := by
    rw [degree_X_pow]; exact degree_sum_fin_lt c₀
  have hg₀m : g₀.Monic := monic_X_pow_add (degree_sum_fin_lt c₀)
  have hg₀n : g₀.natDegree = r := by
    rw [hg₀d, natDegree_add_eq_left_of_degree_lt hdeg, natDegree_X_pow]
  have hg₀I : HasSmallCoeffsIn E 1 g₀ := hasSmallCoeffsIn_one_iff_mem_lifts.2 (X_pow_add_sum_mem_lifts _ r c₀ hc₀)
  have hg₀θ : ‖g₀.eval θ‖ < 1 := by rw [hg₀d, eval_X_pow_add_sum]; exact hc₀'
  obtain ⟨n, c, hc, hrel⟩ := exists_monic_relation_eval (integerRing E) hg (fun i => hgI i) hgθ
    (f := derivative g) (fun i => hgI.derivative i)
  obtain ⟨U, hU, hUy⟩ := exists_norm_mul_eval_sub_one_lt_one E hg' ⟨n, c, hc, by rw [hrel, norm_zero]; exact zero_lt_one⟩
  have hW : HasSmallCoeffsIn E 1 (U.comp (derivative g)) := by
    obtain ⟨U₀, hU₀⟩ := (mem_lifts _).1 (hasSmallCoeffsIn_one_iff_mem_lifts.1 hU)
    obtain ⟨G₀, hG₀⟩ := (mem_lifts _).1 (hasSmallCoeffsIn_one_iff_mem_lifts.1 hgI.derivative)
    exact hasSmallCoeffsIn_one_iff_mem_lifts.2 ((mem_lifts _).2 ⟨U₀.comp G₀, by rw [map_comp, hU₀, hG₀]⟩)
  have hl : ‖(derivative g).eval θ * (U.comp (derivative g)).eval θ - 1‖ < 1 := by
    rw [eval_comp]; exact hUy
  have hit := exists_monic_natDegree_eq_norm_eval_lt hθ hpos hon' hgI hgθ hW hl hg₀m hg₀n hg₀I hg₀θ
  intro ε hε
  obtain ⟨g₁, h1, h2, h3, h4⟩ := hit ε hε
  refine ⟨fun j => -g₁.coeff j, fun j => E.neg_mem (h3 _).1, ?_⟩
  have e := eval_eq_pow_natDegree_add_sum_of_monic h1 θ
  rw [h2] at e
  have key : θ ^ r - ∑ j : Fin r, -g₁.coeff j * θ ^ (j : ℕ) = g₁.eval θ := by
    rw [e]; simp [Finset.sum_neg_distrib]
  rw [key]; exact h4

end PowerSpanApproximation
end Desingularization.SemistableReduction.AlgClosedValuedFields
