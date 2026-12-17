import Desingularization.SemistableReduction.OrthonormalFrames.FieldHull
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.OrthonormalBasisNormOne

section
variable {Q : Type*} [NormedField Q] [IsUltrametricDist Q]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs f
    exact lt_of_le_of_lt hle (h i hi)

theorem one_le_norm_of_norm_sub_lt_one {a b : Q} (hb : 1 ≤ ‖b‖) (hab : ‖a - b‖ < 1) : 1 ≤ ‖a‖ := by
  have h1 : ‖b‖ ≤ max ‖a‖ ‖-(a - b)‖ := by
    have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    simpa using this
  rw [norm_neg] at h1
  rcases le_max_iff.mp h1 with h | h
  · linarith
  · linarith

theorem norm_eq_one_of_norm_sub_lt_one {a b : Q} (ha : ‖a‖ = 1) (hab : ‖a - b‖ < 1) : ‖b‖ = 1 := by
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max a (-(a - b))
    simp only [neg_sub, add_sub_cancel] at this
    rw [norm_sub_rev] at hab
    rcases le_max_iff.mp this with h | h
    · linarith
    · linarith
  · exact one_le_norm_of_norm_sub_lt_one (b := a) (le_of_eq ha.symm) (by rw [norm_sub_rev]; exact hab)

end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.OrthonormalBasisNormOne

namespace Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.OrthonormalBasisNormOne
open MvPolynomial

section
variable {Q : Type*} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [Fact p.Prime] [CharP Q p]

theorem exists_norm_pow_pow_sub_lt_one_of_orthonormal_basis (K' Kj : Subfield Q) {d e : ℕ} (b : Fin d → Q)
    (hb : ∀ i, ‖b i‖ ≤ 1 ∧ ∃ c ∈ K', ‖b i ^ p ^ e - c‖ < 1)
    (hspan : ∀ x ∈ Kj, ∃ c : Fin d → Q, (∀ i, c i ∈ K') ∧ x = ∑ i, c i * b i)
    (horth : ∀ c : Fin d → Q, (∀ i, c i ∈ K') → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖) :
    ∀ a ∈ Kj, ‖a‖ ≤ 1 → ∃ c ∈ K', ‖a ^ p ^ e - c‖ < 1 := by
  intro a ha ha1
  obtain ⟨c, hcK, rfl⟩ := hspan a ha
  choose dd hdK hdd using fun i => (hb i).2
  refine ⟨∑ i, c i ^ p ^ e * dd i,
    K'.sum_mem fun i _ => K'.mul_mem (K'.pow_mem (hcK i) _) (hdK i), ?_⟩
  rw [sum_pow_char_pow, ← Finset.sum_sub_distrib]
  apply norm_sum_lt_one
  intro i _
  rw [mul_pow, ← mul_sub, norm_mul, norm_pow]
  have hci : ‖c i‖ ≤ 1 := (horth c hcK i).trans ha1
  calc ‖c i‖ ^ p ^ e * ‖b i ^ p ^ e - dd i‖ ≤ 1 * ‖b i ^ p ^ e - dd i‖ := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hci
    _ < 1 := by rw [one_mul]; exact hdd i

theorem one_le_norm_eval_of_norm_coeff_eq_one (K' Kj : Subfield Q) (e : ℕ)
    (happ : ∀ a ∈ Kj, ‖a‖ ≤ 1 → ∃ c ∈ K', ‖a ^ p ^ e - c‖ < 1)
    {m : ℕ} (y : Fin m → Q) (hy : ∀ l, ‖y l‖ ≤ 1)
    (hK : ∀ G : MvPolynomial (Fin m) Q, (∀ I, G.coeff I ∈ K') →
      ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval y G‖)
    (G : MvPolynomial (Fin m) Q) (hG : ∀ I, G.coeff I ∈ Kj) (hle : ∀ I, ‖G.coeff I‖ ≤ 1)
    (J0 : Fin m →₀ ℕ) (hJ : ‖G.coeff J0‖ = 1) : 1 ≤ ‖eval y G‖ := by
  classical
  choose! cf hcfK hcf using fun J => happ (G.coeff J) (hG J) (hle J)
  have hq : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set H : MvPolynomial (Fin m) Q := ∑ J ∈ G.support, monomial J (cf J) with hH
  have hJ0 : J0 ∈ G.support := by
    rw [mem_support_iff]; intro h; rw [h, norm_zero] at hJ; exact zero_ne_one hJ
  have hcoefH : H.coeff J0 = cf J0 := by
    simp [hH, coeff_sum, coeff_monomial, hJ0]
  have hcf1 : ‖cf J0‖ = 1 := norm_eq_one_of_norm_sub_lt_one (by rw [norm_pow, hJ, one_pow]) (hcf J0)
  have hexp : ∀ I, (expand (p ^ e) H).coeff I ∈ K' := by
    intro I
    rw [hH, map_sum, coeff_sum]
    refine K'.sum_mem fun J _ => ?_
    rw [expand_monomial, coeff_monomial]
    split_ifs
    · exact hcfK J
    · exact K'.zero_mem
  have h1 : 1 ≤ ‖eval (y ^ p ^ e) H‖ := by
    have := hK (expand (p ^ e) H) hexp ((p ^ e) • J0)
    rwa [coeff_expand_smul _ hq, hcoefH, hcf1, eval_expand] at this
  set mon : (Fin m →₀ ℕ) → Q := fun J => J.prod fun i k => y i ^ k with hmon
  have hmon1 : ∀ J, ‖mon J‖ ≤ 1 := by
    intro J
    simp only [hmon, Finsupp.prod, norm_prod, norm_pow]
    exact Finset.prod_le_one₀ (fun i _ => by positivity)
      fun i _ => pow_le_one₀ (norm_nonneg _) (hy i)
  have hmonq : ∀ J : Fin m →₀ ℕ, (J.prod fun i k => (y ^ p ^ e) i ^ k) = mon J ^ p ^ e := by
    intro J
    simp only [hmon, Finsupp.prod]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Pi.pow_apply, ← pow_mul, ← pow_mul, mul_comm]
  have hA : eval y G ^ p ^ e = ∑ J ∈ G.support, G.coeff J ^ p ^ e * mon J ^ p ^ e := by
    conv_lhs => rw [G.as_sum]
    rw [map_sum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [eval_monomial, mul_pow]
  have hB : eval (y ^ p ^ e) H = ∑ J ∈ G.support, cf J * mon J ^ p ^ e := by
    rw [hH, map_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [eval_monomial, hmonq]
  have hdiff : ‖eval y G ^ p ^ e - eval (y ^ p ^ e) H‖ < 1 := by
    rw [hA, hB, ← Finset.sum_sub_distrib]
    apply norm_sum_lt_one
    intro J _
    rw [← sub_mul, norm_mul, norm_pow]
    exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) (hcf J)
      (pow_le_one₀ (norm_nonneg _) (hmon1 J))
  have h2 := one_le_norm_of_norm_sub_lt_one h1 hdiff
  rw [norm_pow] at h2
  by_contra hlt
  rw [not_le] at hlt
  have := pow_lt_one₀ (norm_nonneg _) hlt hq
  linarith

end
end Desingularization.SemistableReduction.AffinoidFrames.OrthonormalFamilies.OrthonormalBasisNormOne
