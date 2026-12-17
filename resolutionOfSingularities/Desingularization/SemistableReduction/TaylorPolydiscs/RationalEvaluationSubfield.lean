import Desingularization.SemistableReduction.TaylorPolydiscs.NewtonSimpleRootLifting
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ}

noncomputable def expVectorOfFin {p : ℕ} (I : Fin j → Fin p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma expVectorOfFin_apply {p : ℕ} (I : Fin j → Fin p) (m : Fin j) : expVectorOfFin I m = I m := rfl

lemma norm_monomial_eval_eq_pow_degree (hx : ∀ m, ‖x m‖ = l) (K : Fin j →₀ ℕ) :
    ‖K.prod fun m e => x m ^ e‖ = l ^ K.degree := by
  rw [Finsupp.prod, norm_prod, Finsupp.degree]
  simp_rw [norm_pow, hx]
  exact Finset.prod_pow_eq_pow_sum _ _ _

lemma aeval_eq_sum_support (P : MvPolynomial (Fin j) Om) :
    aeval x P = ∑ K ∈ P.support, ((P.coeff K : Om) : H) * K.prod fun m e => x m ^ e := by
  rw [aeval_def, eval₂_eq]; rfl

lemma exists_norm_aeval_le_norm_coeff_mul_pow (hx : ∀ m, ‖x m‖ = l) (P : MvPolynomial (Fin j) Om) (hP : P ≠ 0) :
    ∃ K ∈ P.support, ‖aeval x P‖ ≤ ‖((P.coeff K : Om) : H)‖ * l ^ K.degree := by
  rw [aeval_eq_sum_support]
  have hne : P.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, MvPolynomial.support_eq_empty]; exact hP
  obtain ⟨K, hK, h⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
    (fun K => ((P.coeff K : Om) : H) * K.prod fun m e => x m ^ e)
  exact ⟨K, hK, by rw [norm_mul, norm_monomial_eval_eq_pow_degree hx] at h; exact h⟩

lemma norm_coeff_mul_pow_degree_le_norm_aeval (hg : IsGaussPoint Om l x) (P : MvPolynomial (Fin j) Om) (I : Fin j →₀ ℕ) :
    ‖((P.coeff I : Om) : H)‖ * l ^ I.degree ≤ ‖aeval x P‖ := by
  have h := hg.2 (P.map Om.subtype) (fun I => by rw [coeff_map]; exact (P.coeff I).2) I
  rw [coeff_map, eval_map] at h; exact h

variable {p : ℕ} [Fact p.Prime] [CharP Om p]

lemma dvd_of_coeff_pow_ne_zero (G : MvPolynomial (Fin j) Om) {K : Fin j →₀ ℕ} (h : (G ^ p).coeff K ≠ 0)
    (m : Fin j) : p ∣ K m := by
  classical
  conv at h => lhs; rw [G.as_sum, sum_pow_char, coeff_sum]
  obtain ⟨d, -, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [monomial_pow, coeff_monomial] at hd
  split_ifs at hd with h'
  · rw [← h']; simp
  · exact absurd rfl hd

lemma mod_eq_of_coeff_monomial_mul_pow_ne_zero (I : Fin j → Fin p) (c : Om) (G : MvPolynomial (Fin j) Om) {K : Fin j →₀ ℕ}
    (h : (monomial (expVectorOfFin I) c * G ^ p).coeff K ≠ 0) (m : Fin j) : K m % p = I m := by
  classical
  rw [coeff_monomial_mul'] at h
  split_ifs at h with hle
  · have h1 := dvd_of_coeff_pow_ne_zero G (right_ne_zero_of_mul h) m
    rw [Finsupp.tsub_apply, expVectorOfFin_apply] at h1
    have h2 : (I m : ℕ) ≤ K m := by have := hle m; rwa [expVectorOfFin_apply] at this
    have h3 : (I m : ℕ) < p := (I m).2
    obtain ⟨t, ht⟩ := h1
    have : K m = I m + p * t := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
  · exact absurd rfl h

theorem norm_term_le_norm_sum_of_isGaussPoint (hg : IsGaussPoint Om l x) (c : (Fin j → Fin p) → Om)
    (G : (Fin j → Fin p) → MvPolynomial (Fin j) Om) (J : Fin j → Fin p) :
    ‖(c J : H)‖ * l ^ (expVectorOfFin J).degree * ‖aeval x (G J)‖ ^ p ≤
      ‖∑ I, aeval x (monomial (expVectorOfFin I) (c I) * G I ^ p)‖ := by
  classical
  set F : (Fin j → Fin p) → MvPolynomial (Fin j) Om := fun I => monomial (expVectorOfFin I) (c I) * G I ^ p
  have hFJ : ‖aeval x (F J)‖ = ‖(c J : H)‖ * l ^ (expVectorOfFin J).degree * ‖aeval x (G J)‖ ^ p := by
    simp only [F, map_mul, map_pow, aeval_monomial, norm_mul, norm_pow]
    rw [norm_monomial_eval_eq_pow_degree hg.1]; rfl
  rw [← hFJ]
  by_cases h0 : F J = 0
  · rw [h0, map_zero, norm_zero]; exact norm_nonneg _
  obtain ⟨K, hK, hle⟩ := exists_norm_aeval_le_norm_coeff_mul_pow hg.1 (F J) h0
  have hsum : ∑ I, aeval x (F I) = aeval x (∑ I, F I) := by rw [map_sum]
  rw [hsum]
  refine hle.trans ?_
  have hc : (∑ I, F I).coeff K = (F J).coeff K := by
    rw [coeff_sum, Finset.sum_eq_single J]
    · intro I _ hIndexNe
      by_contra hne
      have hJK := mod_eq_of_coeff_monomial_mul_pow_ne_zero J (c J) (G J) (mem_support_iff.1 hK)
      have hIK := mod_eq_of_coeff_monomial_mul_pow_ne_zero I (c I) (G I) hne
      exact hIndexNe (funext fun m => Fin.ext (by rw [← hIK m, hJK m]))
    · intro h; exact absurd (Finset.mem_univ J) h
  have := norm_coeff_mul_pow_degree_le_norm_aeval hg (∑ I, F I) K
  rwa [hc] at this
end

section
variable {H : Type u} [NormedField H] (Om : Subfield H) {j : ℕ} (x : Fin j → H)

def rationalEvalSubfield : Subfield H where
  carrier := {y | ∃ P Q : MvPolynomial (Fin j) Om, aeval x Q ≠ 0 ∧ y = aeval x P / aeval x Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by
      rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by
      rw [div_add_div _ _ hQ hQ']; simp⟩
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    exact ⟨-P, Q, hQ, by rw [map_neg, neg_div]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : aeval x P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, by rw [inv_div]⟩

lemma sup_closure_le_rationalEvalSubfield : Om ⊔ Subfield.closure (Set.range x) ≤ rationalEvalSubfield Om x := by
  refine sup_le (fun c hc => ⟨C ⟨c, hc⟩, 1, by simp, by simp; rfl⟩) ((Subfield.closure_le).2 ?_)
  rintro _ ⟨m, rfl⟩
  exact ⟨X m, 1, by simp, by simp⟩

lemma exists_eq_div_of_mem_sup_closure {y : H} (hy : y ∈ Om ⊔ Subfield.closure (Set.range x)) :
    ∃ P Q : MvPolynomial (Fin j) Om, aeval x Q ≠ 0 ∧ y = aeval x P / aeval x Q := sup_closure_le_rationalEvalSubfield Om x hy

lemma aeval_mem_sup_closure (P : MvPolynomial (Fin j) Om) :
    aeval x P ∈ Om ⊔ Subfield.closure (Set.range x) := by
  induction P using MvPolynomial.induction_on with
  | C c => exact le_sup_left (a := Om) (by simp only [aeval_C]; exact c.2)
  | add P Q hP hQ => rw [map_add]; exact add_mem hP hQ
  | mul_X P m hP =>
    rw [map_mul, aeval_X]
    exact mul_mem hP (le_sup_right (a := Om) (Subfield.subset_closure ⟨m, rfl⟩))
end

section
variable {H : Type u} [NormedField H] {Om : Subfield H} {j : ℕ} {p : ℕ} [Fact p.Prime] [CharP Om p]

lemma exists_eq_sum_monomial_mul_pow (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (N : MvPolynomial (Fin j) Om) :
    ∃ G : (Fin j → Fin p) → MvPolynomial (Fin j) Om, N = ∑ I, monomial (expVectorOfFin I) 1 * G I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  induction N using MvPolynomial.induction_on' with
  | monomial K c =>
    obtain ⟨d, hd⟩ := hperf c
    let I : Fin j → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.pos⟩
    let K' : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    refine ⟨Pi.single I (monomial K' d), ?_⟩
    rw [Finset.sum_eq_single I (fun I' _ h => by
        rw [Pi.single_eq_of_ne h, zero_pow hp.ne_zero, mul_zero]) (by simp)]
    have hK : expVectorOfFin I + p • K' = K := by
      ext m
      rw [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, expVectorOfFin_apply]
      show K m % p + p * (K m / p) = K m
      exact Nat.mod_add_div (K m) p
    rw [Pi.single_eq_same, monomial_pow, monomial_mul, one_mul, hd, hK]
  | add P Q hP hQ =>
    obtain ⟨G, hG⟩ := hP
    obtain ⟨G', hG'⟩ := hQ
    refine ⟨G + G', ?_⟩
    rw [hG, hG', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Pi.add_apply, add_pow_char, mul_add]
end

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
