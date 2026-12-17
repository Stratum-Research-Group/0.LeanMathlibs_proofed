import Desingularization.SemistableReduction.TaylorPolydiscs.RationalEvaluationSubfield
open MvPolynomial Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

lemma prod_pow_expVectorOfFin_eq (hlam : lam ≠ 0) (I : Fin j → Fin p) :
    (expVectorOfFin I).prod (fun m e => x m ^ e) = (∏ m, (x m / lam) ^ (I m : ℕ)) * ∏ m, lam ^ (I m : ℕ) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun m _ => ?_
  rw [expVectorOfFin_apply, div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hlam)]

lemma degree_expVectorOfFin (I : Fin j → Fin p) : (expVectorOfFin I).degree = ∑ m, (I m : ℕ) := by
  rw [Finsupp.degree_eq_sum]; rfl

theorem exists_sum_monomial_div_mul_pow_of_mem_sup (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlam : lam ≠ 0) {y : H}
    (hy : y ∈ Om ⊔ Subfield.closure (Set.range x)) :
    ∃ a : (Fin j → Fin p) → H, (∀ I, a I ∈ Om ⊔ Subfield.closure (Set.range x)) ∧
      y = ∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_div_of_mem_sup_closure Om x hy
  obtain ⟨G, hG⟩ := exists_eq_sum_monomial_mul_pow hperf (P * Q ^ (p - 1))
  have hmu : ∀ I : Fin j → Fin p, ∃ d : Om, d ^ p = ∏ m, (⟨lam, hlamO⟩ : Om) ^ (I m : ℕ) :=
    fun I => hperf _
  choose μ hμ using hmu
  refine ⟨fun I => (μ I : H) * aeval x (G I) / aeval x Q, fun I => ?_, ?_⟩
  · refine div_mem (mul_mem (le_sup_left (a := Om) (μ I).2) (aeval_mem_sup_closure Om x _)) (aeval_mem_sup_closure Om x _)
  · have h1 : aeval x P / aeval x Q = aeval x (P * Q ^ (p - 1)) / aeval x Q ^ p := by
      have : aeval x Q ^ p = aeval x Q * aeval x Q ^ (p - 1) := by
        rw [← pow_succ']; congr 1; exact (Nat.sub_add_cancel hp.one_le).symm
      rw [map_mul, map_pow, this]
      field_simp
    rw [h1, hG, map_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    have hμ' : (μ I : H) ^ p = ∏ m, lam ^ (I m : ℕ) := by
      have := congrArg (fun c : Om => (c : H)) (hμ I); simpa using this
    rw [map_mul, map_pow, aeval_monomial, map_one, one_mul, prod_pow_expVectorOfFin_eq hlam, div_pow, mul_pow,
      hμ']
    field_simp

theorem norm_pow_le_norm_sum_of_mem_sup (hg : IsGaussPoint Om l x) (hl : 0 < l) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (a : (Fin j → Fin p) → H) (ha : ∀ I, a I ∈ Om ⊔ Subfield.closure (Set.range x))
    (J : Fin j → Fin p) : ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p‖ := by
  classical
  have hlam : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  have hrep := fun I => exists_eq_div_of_mem_sup_closure Om x (ha I)
  choose P Q hQ hPQ using hrep
  set D := ∏ I, aeval x (Q I) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.2 fun I _ => hQ I
  set R : (Fin j → Fin p) → MvPolynomial (Fin j) Om :=
    fun I => P I * ∏ I' ∈ Finset.univ.erase I, Q I' with hR
  have haR : ∀ I, aeval x (R I) = a I * D := fun I => by
    rw [hR, map_mul, map_prod, hPQ I, hD, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    field_simp [hQ I]
  let c : (Fin j → Fin p) → Om := fun I => (∏ m, (⟨lam, hlamO⟩ : Om) ^ (I m : ℕ))⁻¹
  have hc : ∀ I, (c I : H) = (∏ m, lam ^ (I m : ℕ))⁻¹ := fun I => by simp [c]
  have hsum : ∑ I, aeval x (monomial (expVectorOfFin I) (c I) * R I ^ p) =
      (∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p) * D ^ p := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, aeval_monomial, haR, prod_pow_expVectorOfFin_eq hlam]
    show (c I : H) * _ * _ = _
    rw [hc]
    have : (∏ m, lam ^ (I m : ℕ)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ hlam
    field_simp
    ring
  have h := norm_term_le_norm_sum_of_isGaussPoint hg c R J
  rw [hsum, norm_mul, norm_pow (D), haR, norm_mul, mul_pow] at h
  have hcn : ‖(c J : H)‖ * l ^ (expVectorOfFin J).degree = 1 := by
    rw [hc, norm_inv, norm_prod, degree_expVectorOfFin, ← Finset.prod_pow_eq_pow_sum]
    simp_rw [norm_pow, hlaml]
    rw [inv_mul_cancel₀ (Finset.prod_ne_zero_iff.2 fun m _ => pow_ne_zero _ hl.ne')]
  rw [hcn, one_mul] at h
  have hDp : 0 < ‖D‖ ^ p := pow_pos (norm_pos_iff.2 hD0) _
  exact le_of_mul_le_mul_right h hDp
end

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] {Om : Subfield H} {j : ℕ}
  {x : Fin j → H} {l : ℝ} {p : ℕ} [Fact p.Prime] [CharP H p] [CharP Om p] {lam : H}

lemma norm_prod_div_pow_eq_one (hx : ∀ m, ‖x m‖ = l) (hl : 0 < l) (hlaml : ‖lam‖ = l) (I : Fin j → Fin p) :
    ‖∏ m, (x m / lam) ^ (I m : ℕ)‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun m _ => ?_
  rw [norm_pow, norm_div, hx, hlaml, div_self hl.ne', one_pow]

lemma sum_mul_sub_pow_char (u : (Fin j → Fin p) → H) (a b : (Fin j → Fin p) → H) :
    ∑ I, u I * (a I - b I) ^ p = ∑ I, u I * a I ^ p - ∑ I, u I * b I ^ p := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun I _ => by rw [sub_pow_char, mul_sub]

theorem norm_pow_le_norm_sum_of_mem_closure (hg : IsGaussPoint Om l x) (hl : 0 < l) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    (a : (Fin j → Fin p) → H) (ha : ∀ I, a I ∈ H₀) (J : Fin j → Fin p) :
    ‖a J‖ ^ p ≤ ‖∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p‖ := by
  classical
  have hp := (Fact.out : p.Prime)
  set u : (Fin j → Fin p) → H := fun I => ∏ m, (x m / lam) ^ (I m : ℕ) with hu
  set S := ∑ I, u I * a I ^ p with hS
  have key : ∀ δ : ℝ, 0 < δ → ‖a J‖ ^ p ≤ max ‖S‖ (δ ^ p) := by
    intro δ hδ
    have hb : ∀ I, ∃ b ∈ (Om ⊔ Subfield.closure (Set.range x) : Subfield H), dist (a I) b < δ :=
      fun I => Metric.mem_closure_iff.1 (by rw [← hH₀]; exact ha I) δ hδ
    choose b hbM hbd using hb
    have h1 := norm_pow_le_norm_sum_of_mem_sup hg hl hlamO hlaml b hbM J
    have h2 : ∑ I, u I * b I ^ p = S - ∑ I, u I * (a I - b I) ^ p := by
      rw [sum_mul_sub_pow_char, hS]; ring
    have h3 : ‖∑ I, u I * (a I - b I) ^ p‖ ≤ δ ^ p := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg hδ.le _) fun I _ => ?_
      rw [norm_mul, hu, norm_prod_div_pow_eq_one hg.1 hl hlaml, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (by rw [← dist_eq_norm]; exact (hbd I).le) _
    have h4 : ‖b J‖ ^ p ≤ max ‖S‖ (δ ^ p) := by
      refine h1.trans ?_
      show ‖∑ I, u I * b I ^ p‖ ≤ _
      rw [h2]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
      rw [norm_neg]; exact h3
    have h5 : ‖a J‖ ≤ max ‖b J‖ δ := by
      have : a J = b J + (a J - b J) := by ring
      rw [this]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max le_rfl ?_)
      rw [← dist_eq_norm]; exact (hbd J).le
    calc ‖a J‖ ^ p ≤ (max ‖b J‖ δ) ^ p := pow_le_pow_left₀ (norm_nonneg _) h5 _
      _ = max (‖b J‖ ^ p) (δ ^ p) := by
          rcases le_total ‖b J‖ δ with h | h
          · rw [max_eq_right h, max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
          · rw [max_eq_left h, max_eq_left (pow_le_pow_left₀ hδ.le h _)]
      _ ≤ max ‖S‖ (δ ^ p) := max_le h4 (le_max_right _ _)
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ‖a J‖ := by
    by_contra h0; push Not at h0
    have : ‖a J‖ = 0 := le_antisymm h0 (norm_nonneg _)
    rw [this, zero_pow hp.ne_zero] at hlt; exact absurd hlt (not_lt.2 (norm_nonneg _))
  have h := key (‖a J‖ / 2) (by positivity)
  have hlt2 : (‖a J‖ / 2) ^ p < ‖a J‖ ^ p :=
    pow_lt_pow_left₀ (by linarith) (by positivity) hp.ne_zero
  rcases le_total ‖S‖ ((‖a J‖ / 2) ^ p) with h' | h'
  · rw [max_eq_right h'] at h; linarith
  · rw [max_eq_left h'] at h; linarith

theorem exists_eq_sum_pow_of_mem_closure [CompleteSpace H] (hg : IsGaussPoint Om l x) (hl : 0 < l)
    (hperf : ∀ c : Om, ∃ d : Om, d ^ p = c) (hlamO : lam ∈ Om) (hlaml : ‖lam‖ = l)
    (H₀ : Subfield H) (hH₀ : (H₀ : Set H) = closure (Om ⊔ Subfield.closure (Set.range x) : Subfield H))
    {y : H} (hy : y ∈ H₀) :
    ∃ a : (Fin j → Fin p) → H, (∀ I, a I ∈ H₀) ∧ y = ∑ I, (∏ m, (x m / lam) ^ (I m : ℕ)) * a I ^ p := by
  classical
  have hp := (Fact.out : p.Prime)
  have hlam : lam ≠ 0 := by rintro rfl; rw [norm_zero] at hlaml; linarith
  set M : Subfield H := Om ⊔ Subfield.closure (Set.range x) with hM
  rw [← SetLike.mem_coe, hH₀] at hy
  obtain ⟨s, hsM, hsy⟩ := mem_closure_iff_seq_limit.1 hy
  have hdec := fun n => exists_sum_monomial_div_mul_pow_of_mem_sup (x := x) hperf hlamO hlam (hsM n)
  choose a haM has using hdec
  set u : (Fin j → Fin p) → H := fun I => ∏ m, (x m / lam) ^ (I m : ℕ) with hu
  have hcs : ∀ I, CauchySeq fun n => a n I := by
    intro I
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.1 hsy.cauchySeq) (ε ^ p) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := norm_pow_le_norm_sum_of_mem_sup hg hl hlamO hlaml (fun I => a n I - a N I)
      (fun I => sub_mem (haM n I) (haM N I)) I
    rw [sum_mul_sub_pow_char, ← has, ← has] at h1
    have h2 := hN n hn
    rw [dist_eq_norm] at h2 ⊢
    exact lt_of_pow_lt_pow_left₀ p hε.le (h1.trans_lt h2)
  have hlim := fun I => cauchySeq_tendsto_of_complete (hcs I)
  choose A hA using hlim
  refine ⟨A, fun I => ?_, ?_⟩
  · rw [← SetLike.mem_coe, hH₀]
    exact mem_closure_of_tendsto (hA I) (Filter.Eventually.of_forall fun n => haM n I)
  · have ht : Filter.Tendsto (fun n => ∑ I, u I * a n I ^ p) Filter.atTop
        (nhds (∑ I, u I * A I ^ p)) :=
      tendsto_finsetSum _ fun I _ => ((hA I).pow p).const_mul (u I)
    have : (fun n => ∑ I, u I * a n I ^ p) = s := funext fun n => (has n).symm
    rw [this] at ht
    exact tendsto_nhds_unique hsy ht
end

end Desingularization.SemistableReduction.UniversalPolydiscs.BoundedAtRadius
