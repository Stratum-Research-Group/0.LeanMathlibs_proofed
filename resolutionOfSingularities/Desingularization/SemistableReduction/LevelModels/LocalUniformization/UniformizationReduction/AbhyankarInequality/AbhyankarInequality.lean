import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal
open MvPolynomial
open Desingularization.SemistableReduction.PositiveCharUniformization

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem exists_valuation_aeval_eq_of_isResidueAlgIndependent (hv : ∀ a, v (algebraMap C L a) = vC a) {s : ℕ} {W : Fin s → L}
    (hW : IsResidueAlgIndependent vC v W) {Q : MvPolynomial (Fin s) C} (hQ : Q ≠ 0) :
    ∃ γ : C, γ ≠ 0 ∧ v (aeval W Q) = vC γ := by
  classical
  obtain ⟨d, hd, hmax⟩ := Q.support.exists_max_image (fun e => vC (Q.coeff e)) (support_nonempty.2 hQ)
  have hγ : Q.coeff d ≠ 0 := mem_support_iff.1 hd
  have hγ' : vC (Q.coeff d) ≠ 0 := (Valuation.ne_zero_iff vC).2 hγ
  have hle : ∀ e, vC (Q.coeff e) ≤ vC (Q.coeff d) := fun e => by
    by_cases he : e ∈ Q.support
    · exact hmax e he
    · rw [notMem_support_iff.1 he, map_zero]; exact zero_le
  refine ⟨Q.coeff d, hγ, ?_⟩
  have h1 := hW (MvPolynomial.C (Q.coeff d)⁻¹ * Q) (fun e => by
      rw [coeff_C_mul, map_mul, map_inv₀, ← inv_mul_cancel₀ hγ']
      exact mul_le_mul_of_nonneg_left (hle e) (zero_le))
    ⟨d, by rw [coeff_C_mul, map_mul, map_inv₀, inv_mul_cancel₀ hγ']⟩
  rw [map_mul, aeval_C, map_mul, hv, map_inv₀] at h1
  calc v (aeval W Q) = vC (Q.coeff d) * ((vC (Q.coeff d))⁻¹ * v (aeval W Q)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hγ', one_mul]
    _ = vC (Q.coeff d) := by rw [h1, mul_one]

theorem eq_of_valuation_monomial_eq_of_isValueIndependent {r : ℕ} {x : Fin r → L} (hx : IsValueIndependent vC v x) {d d' : Fin r →₀ ℕ} {γ γ' : C}
    (hγ : γ ≠ 0) (hγ' : γ' ≠ 0)
    (h : vC γ * ∏ i, v (x i) ^ d i = vC γ' * ∏ i, v (x i) ^ d' i) : d = d' := by
  have hne : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx.1 i)
  have hP : (∏ i, v (x i) ^ d' i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hne i)
  have hg : vC γ ≠ 0 := (Valuation.ne_zero_iff vC).2 hγ
  have h1 : ∏ i, v (x i) ^ ((d i : ℤ) - d' i) = vC (γ' / γ) := by
    simp_rw [zpow_sub₀ (hne _), zpow_natCast]
    rw [Finset.prod_div_distrib, map_div₀, div_eq_div_iff hP hg, ← h]
    exact mul_comm _ _
  have h2 := hx.2 _ _ (div_ne_zero hγ' hγ) h1
  ext i
  have h3 := congrFun h2 i
  simp only [Pi.zero_apply, sub_eq_zero] at h3
  exact_mod_cast h3

theorem eval₂_ne_zero_of_isValueIndependent (hv : ∀ a, v (algebraMap C L a) = vC a) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : IsValueIndependent vC v x) (hW : IsResidueAlgIndependent vC v W) (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) C))
    (hP : P ≠ 0) : eval₂ (aeval W).toRingHom x P ≠ 0 := by
  classical
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hg : ∀ d ∈ P.support, ∃ γ : C, γ ≠ 0 ∧ v (T d) = vC γ * ∏ i, v (x i) ^ d i := fun d hd => by
    obtain ⟨γ, hγ, e⟩ := exists_valuation_aeval_eq_of_isResidueAlgIndependent hv hW (mem_support_iff.1 hd)
    exact ⟨γ, hγ, by simp only [T, map_mul, map_prod, map_pow, e]⟩
  choose! γ hγ hT using hg
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) (support_nonempty.2 hP)
  have hsum : v (∑ d ∈ P.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 ?_
    rw [hT _ hd'.1, hT _ hd] at e
    exact eq_of_valuation_monomial_eq_of_isValueIndependent hx (hγ _ hd'.1) (hγ _ hd) e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  intro h0
  rw [heq] at h0
  rw [h0, map_zero, hT _ hd] at hsum
  exact mul_ne_zero ((Valuation.ne_zero_iff vC).2 (hγ _ hd))
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).2 (hx.1 i))) hsum.symm

theorem aeval_sum_elim_eq_eval₂_sumAlgEquiv {r s : ℕ} (x : Fin r → L) (W : Fin s → L) (Q : MvPolynomial (Fin r ⊕ Fin s) C) :
    aeval (Sum.elim x W) Q = eval₂ (aeval W).toRingHom x (sumAlgEquiv C (Fin r) (Fin s) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [sumAlgEquiv_C_inl]; simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p n hp =>
    rcases n with i | j
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inl]; simp
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inr]; simp

theorem algebraicIndependent_sum_elim_of_isValueIndependent (hv : ∀ a, v (algebraMap C L a) = vC a) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : IsValueIndependent vC v x) (hW : IsResidueAlgIndependent vC v W) : AlgebraicIndependent C (Sum.elim x W) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hne
  have hP : sumAlgEquiv C (Fin r) (Fin s) Q ≠ 0 := fun h =>
    hne ((sumAlgEquiv C (Fin r) (Fin s)).injective (by rw [h, map_zero]))
  exact eval₂_ne_zero_of_isValueIndependent hv hx hW _ hP (by rw [← aeval_sum_elim_eq_eval₂_sumAlgEquiv, hQ])

theorem isValueIndependent_fin_zero (x : Fin 0 → L) : IsValueIndependent vC v x :=
  ⟨fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem isResidueAlgIndependent_fin_zero (hv : ∀ a, v (algebraMap C L a) = vC a) (W : Fin 0 → L) : IsResidueAlgIndependent vC v W := by
  intro P _ ⟨d, hd⟩
  rw [MvPolynomial.eq_C_of_isEmpty P, aeval_C, hv, ← hd, Subsingleton.elim d 0]

theorem trdeg_eq_of_hasTranscendenceBasisOfCard {n : ℕ} (h : HasTranscendenceBasisOfCard C L n) : Algebra.trdeg C L = n := by
  obtain ⟨b, hb⟩ := h
  have h1 := hb.lift_cardinalMk_eq_trdeg
  simp at h1
  exact h1.symm

end Desingularization.SemistableReduction.TerminalPresentations.LocalUniformization.AbhyankarInequality
