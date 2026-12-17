import Foliation.CodimOne.Local.DerivationExponentialFlowOnCompletion
import Foliation.Curves.Local.Derivations.ValueGroup
import Foliation.Curves.Local.Derivations.ValueGroupBasisAndResidueTranscendence
import Foliation.Curves.Local.NormalModule.RelativeAlgebraicClosure

universe u

open Polynomial

namespace Foliation.CodimOne.Local

section Roots

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_sub_le_max_of_ultrametric (x y : Ω) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]
  have := IsUltrametricDist.norm_add_le_max x (-y)
  rwa [norm_neg] at this

theorem norm_finset_sum_lt_one_of_ultrametric {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem norm_coeff_le_of_roots_far (b : Ω) (hb : ‖b‖ ≤ 1) : ∀ s : Multiset Ω, (∀ r ∈ s, 1 ≤ ‖b - r‖) →
    ∀ j, ‖((s.map fun r => X - C r).prod).coeff j‖ ≤ ‖((s.map fun r => X - C r).prod).eval b‖ := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro _ j
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one, eval_one, norm_one]
    split_ifs <;> simp
  | cons a s ih =>
    intro hs j
    have hs' : ∀ r ∈ s, 1 ≤ ‖b - r‖ := fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha : 1 ≤ ‖b - a‖ := hs a (Multiset.mem_cons_self a s)
    have hP := ih hs'
    rw [Multiset.map_cons, Multiset.prod_cons, eval_mul, norm_mul, eval_sub, eval_X, eval_C]
    set P := (s.map fun r => X - C r).prod
    have hmax : max 1 ‖a‖ ≤ ‖b - a‖ := by
      refine max_le ha ?_
      have e : a = b - (b - a) := by ring
      calc ‖a‖ = ‖b - (b - a)‖ := by rw [← e]
        _ ≤ max ‖b‖ ‖b - a‖ := norm_sub_le_max_of_ultrametric _ _
        _ ≤ ‖b - a‖ := max_le (hb.trans ha) le_rfl
    have hM0 : 0 ≤ ‖P.eval b‖ := norm_nonneg _
    have h1 : (0 : ℝ) ≤ max 1 ‖a‖ := le_trans zero_le_one (le_max_left _ _)
    have hc : ‖((X - C a) * P).coeff j‖ ≤ max 1 ‖a‖ * ‖P.eval b‖ := by
      rw [sub_mul, coeff_sub, coeff_C_mul]
      rcases j with _ | i
      · rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
        exact mul_le_mul (le_max_right _ _) (hP 0) (norm_nonneg _) h1
      · rw [coeff_X_mul]
        refine le_trans (norm_sub_le_max_of_ultrametric _ _) (max_le ?_ ?_)
        · exact le_trans (hP i) (le_mul_of_one_le_left hM0 (le_max_left _ _))
        · rw [norm_mul]; exact mul_le_mul (le_max_right _ _) (hP (i + 1)) (norm_nonneg _) h1
    exact le_trans hc (mul_le_mul_of_nonneg_right hmax hM0)

theorem exists_root_near_of_norm_eval_lt_one [IsAlgClosed Ω] (Q : Polynomial Ω) (b : Ω) (hb : ‖b‖ ≤ 1) (j : ℕ) (hj : 1 ≤ ‖Q.coeff j‖)
    (hQb : ‖Q.eval b‖ < 1) : ∃ r ∈ Q.roots, ‖b - r‖ < 1 := by
  by_contra hcon
  push_neg at hcon
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C (p := Q) IsAlgClosed.card_roots_eq_natDegree
  have key := norm_coeff_le_of_roots_far b hb Q.roots hcon j
  have e1 : Q.coeff j = Q.leadingCoeff * ((Q.roots.map fun r => X - C r).prod).coeff j := by
    conv_lhs => rw [← hsplit]
    rw [coeff_C_mul]
  have e2 : Q.eval b = Q.leadingCoeff * ((Q.roots.map fun r => X - C r).prod).eval b := by
    conv_lhs => rw [← hsplit]
    rw [eval_mul, eval_C]
  have : ‖Q.coeff j‖ ≤ ‖Q.eval b‖ := by
    rw [e1, e2, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left key (norm_nonneg _)
  linarith

end Roots

section Perturb

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [IsAlgClosed Ω]

theorem exists_near_algebraicClosure_of_norm_eval_lt_one (L : IntermediateField k Ω) (b : Ω) (hb : ‖b‖ ≤ 1) (n : ℕ) (p β : ℕ → Ω)
    (hβ : ∀ i, β i ∈ Curves.Local.Derivations.relAlgClosure L) (hpb : ∀ i < n, ‖p i - β i‖ < 1) (j : ℕ) (hjn : j < n) (hj : 1 ≤ ‖β j‖)
    (hsum : ‖∑ i ∈ Finset.range n, p i * b ^ i‖ < 1) : ∃ r ∈ Curves.Local.Derivations.relAlgClosure L, ‖b - r‖ < 1 := by
  classical
  set A := Curves.Local.Derivations.relAlgClosure L
  let Q' : Polynomial A := ∑ i ∈ Finset.range n, C (⟨β i, hβ i⟩ : A) * X ^ i
  let Q : Polynomial Ω := Q'.map (algebraMap A Ω)
  have hQc : ∀ i, Q.coeff i = if i < n then β i else 0 := by
    intro i
    simp only [Q, Q', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, finsetSum_coeff,
      coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq (Finset.range n) i]
    simp only [Finset.mem_range]
    split_ifs <;> rfl
  have hQe : Q.eval b = ∑ i ∈ Finset.range n, β i * b ^ i := by
    simp only [Q, Q', Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C, eval_finsetSum,
      eval_mul, eval_pow, eval_X, eval_C]
    rfl
  have hQb : ‖Q.eval b‖ < 1 := by
    have e : Q.eval b = ∑ i ∈ Finset.range n, p i * b ^ i + ∑ i ∈ Finset.range n, (β i - p i) * b ^ i := by
      rw [hQe, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hsum ?_)
    apply norm_finset_sum_lt_one_of_ultrametric
    intro i hi
    rw [Finset.mem_range] at hi
    rw [norm_mul, norm_pow, ← norm_neg, neg_sub]
    calc ‖p i - β i‖ * ‖b‖ ^ i ≤ ‖p i - β i‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hpb i hi
  have hjc : 1 ≤ ‖Q.coeff j‖ := by rw [hQc, if_pos hjn]; exact hj
  obtain ⟨r, hr, hbr⟩ := exists_root_near_of_norm_eval_lt_one Q b hb j hjc hQb
  refine ⟨r, ?_, hbr⟩
  have hQ0 : Q ≠ 0 := by
    intro h; rw [h, coeff_zero, norm_zero] at hjc; linarith
  have hQ'0 : Q' ≠ 0 := by
    intro h; apply hQ0; simp [Q, h]
  have hroot : Polynomial.aeval r Q' = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map]
    exact (Polynomial.mem_roots hQ0).mp hr
  exact Curves.Local.NormalModule.relAlgClosure_closed L r ⟨Q', hQ'0, hroot⟩

end Perturb

end Foliation.CodimOne.Local
