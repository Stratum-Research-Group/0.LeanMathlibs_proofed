import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleCoeffBounds
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace InvariantField
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Classical in
noncomputable def partialMonomialSum (K₀ : IntermediateField k Ω) {j : ℕ} (T : Fin j → Ω) (p : MvPolynomial (Fin j) K₀)
    (P : (Fin j →₀ ℕ) → Prop) : Ω :=
  ∑ d ∈ p.support, if P d then ((p.coeff d : K₀) : Ω) * ∏ i, T i ^ d i else 0

theorem prod_pow_eq_pow_mul_prod_ite {j : ℕ} (T : Fin j → Ω) (d : Fin j →₀ ℕ) (i : Fin j) :
    ∏ i', T i' ^ d i' = T i ^ d i * ∏ i', (if i' = i then 1 else T i' ^ d i') := by
  classical
  calc ∏ i', T i' ^ d i'
      = ∏ i', ((if i' = i then T i' ^ d i' else 1) * (if i' = i then 1 else T i' ^ d i')) :=
        Finset.prod_congr rfl fun i' _ => by split_ifs <;> simp
    _ = _ := by rw [Finset.prod_mul_distrib]; simp

theorem valuation_partialMonomialSum_degree_le {K₀ : IntermediateField k Ω} {j : ℕ} (T : Fin j → Ω) (p : MvPolynomial (Fin j) K₀) (i : Fin j)
    (hgi : ∀ G : Polynomial Ω, (∀ e, G.coeff e ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ)) →
      ∀ e, w (G.coeff e) * w (T i) ^ e ≤ w (G.eval (T i)))
    (P : (Fin j →₀ ℕ) → Prop) (e : ℕ) :
    w (partialMonomialSum K₀ T p fun d => P d ∧ d i = e) ≤ w (partialMonomialSum K₀ T p P) := by
  classical
  set F := K₀ ⊔ adjoin k (T '' {i}ᶜ) with hF
  set D := p.support.sup fun d => d i with hD
  have hDle : ∀ d ∈ p.support, d i ≤ D := fun d hd => Finset.le_sup (f := fun d => d i) hd
  let h : ℕ → Ω := fun e' => ∑ d ∈ p.support,
    if P d ∧ d i = e' then ((p.coeff d : K₀) : Ω) * ∏ i', (if i' = i then 1 else T i' ^ d i') else 0
  have hhF : ∀ e', h e' ∈ F := by
    intro e'
    refine sum_mem fun d _ => ?_
    split_ifs
    · refine mul_mem ((le_sup_left : K₀ ≤ F) (p.coeff d).2) (prod_mem fun i' _ => ?_)
      split_ifs with hi'
      · exact one_mem _
      · exact pow_mem ((le_sup_right : adjoin k (T '' {i}ᶜ) ≤ F) (subset_adjoin k _ ⟨i', hi', rfl⟩)) _
    · exact zero_mem _
  have hpart : ∀ e', T i ^ e' * h e' = partialMonomialSum K₀ T p fun d => P d ∧ d i = e' := by
    intro e'
    simp only [partialMonomialSum, h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hd
    · rw [prod_pow_eq_pow_mul_prod_ite T d i, hd.2]; ring
    · rw [mul_zero]
  set G : Polynomial Ω := ∑ e' ∈ Finset.range (D + 1), monomial e' (h e') with hG
  have hGc : ∀ e', G.coeff e' = if e' ∈ Finset.range (D + 1) then h e' else 0 := by
    intro e'; rw [hG, finsetSum_coeff]; simp only [Polynomial.coeff_monomial_apply]; rw [Finset.sum_ite_eq']
  have hCoeffMem : ∀ e', G.coeff e' ∈ F := fun e' => by
    rw [hGc]; split_ifs
    · exact hhF e'
    · exact zero_mem _
  have hGe : G.eval (T i) = partialMonomialSum K₀ T p P := by
    rw [hG, eval_finsetSum]
    simp only [eval_monomial]
    simp only [fun e' => (mul_comm (h e') (T i ^ e')), hpart, partialMonomialSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    by_cases hP : P d
    · rw [if_pos hP]
      simp only [hP, true_and]
      rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le (hDle d hd)))]
    · rw [if_neg hP]; simp [hP]
  by_cases heD : e ≤ D
  · have h1 := hgi G hCoeffMem e
    rw [hGc, if_pos (Finset.mem_range.2 (Nat.lt_succ_of_le heD)), hGe] at h1
    rw [← hpart, map_mul, map_pow, mul_comm]; exact h1
  · have : (partialMonomialSum K₀ T p fun d => P d ∧ d i = e) = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      rw [if_neg]; rintro ⟨-, hde⟩; exact heD (hde ▸ hDle d hd)
    rw [this, map_zero]; exact bot_le

theorem isGaussTuple_of_forall_coeff_mul_pow_le_eval {K₀ : IntermediateField k Ω} {j : ℕ} (T : Fin j → Ω)
    (hgi : ∀ i, ∀ G : Polynomial Ω, (∀ e, G.coeff e ∈ K₀ ⊔ adjoin k (T '' {i}ᶜ)) →
      ∀ e, w (G.coeff e) * w (T i) ^ e ≤ w (G.eval (T i))) :
    IsGaussTuple w K₀.val T (fun i => w (T i)) := by
  classical
  refine ⟨fun i => rfl, fun p d => ?_⟩
  have hall : ∀ s : Finset (Fin j),
      w (partialMonomialSum K₀ T p fun d' => ∀ i ∈ s, d' i = d i) ≤ w (partialMonomialSum K₀ T p fun _ => True) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      have he : (fun d' : Fin j →₀ ℕ => ∀ i' ∈ insert i s, d' i' = d i') =
          fun d' => (∀ i' ∈ s, d' i' = d i') ∧ d' i = d i := by
        funext d'; apply propext; simp only [Finset.mem_insert, forall_eq_or_imp]; exact and_comm
      rw [he]; exact (valuation_partialMonomialSum_degree_le T p i (hgi i) _ (d i)).trans ih
  have h := hall Finset.univ
  have hu : (fun d' : Fin j →₀ ℕ => ∀ i ∈ Finset.univ, d' i = d i) = fun d' => d' = d := by
    funext d'; apply propext; simp only [Finset.mem_univ, true_implies]
    exact ⟨fun h => Finsupp.ext h, fun h i => h ▸ rfl⟩
  have ht : partialMonomialSum K₀ T p (fun _ => True) = MvPolynomial.eval₂ (K₀.val : K₀ →+* Ω) T p := by
    rw [partialMonomialSum, MvPolynomial.eval₂_eq']; simp
  have hd : partialMonomialSum K₀ T p (fun d' => d' = d) = ((p.coeff d : K₀) : Ω) * ∏ i, T i ^ d i := by
    rw [partialMonomialSum]
    by_cases hd : d ∈ p.support
    · refine (Finset.sum_eq_single_of_mem d hd ?_).trans ?_
      · intro b _ hb; exact if_neg hb
      · exact if_pos rfl
    · refine (Finset.sum_eq_zero ?_).trans ?_
      · intro b hb
        have hbd : b ≠ d := fun hbd => hd (hbd ▸ hb)
        exact if_neg hbd
      · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  rw [hu, ht, hd, map_mul, map_prod] at h
  simp only [map_pow] at h
  exact h

end InvariantField
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
