import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
open scoped NNReal
open MvPolynomial
open Desingularization.SemistableReduction.PositiveCharUniformization

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality

variable {C L : Type u} [Field C] [Field L] [Algebra C L] {vC : Valuation C ℝ≥0} {v : Valuation L ℝ≥0}

theorem isResidueAlgIndependent_valuation (hv : ∀ a, v (algebraMap C L a) = vC a) {s : ℕ} {W : Fin s → L}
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

theorem isValueIndependent_injective {r : ℕ} {x : Fin r → L} (hx : IsValueIndependent vC v x) {d d' : Fin r →₀ ℕ} {γ γ' : C}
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

theorem eval_ne_zero (hv : ∀ a, v (algebraMap C L a) = vC a) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : IsValueIndependent vC v x) (hW : IsResidueAlgIndependent vC v W) (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) C))
    (hP : P ≠ 0) : eval₂ (aeval W).toRingHom x P ≠ 0 := by
  classical
  let T : (Fin r →₀ ℕ) → L := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hg : ∀ d ∈ P.support, ∃ γ : C, γ ≠ 0 ∧ v (T d) = vC γ * ∏ i, v (x i) ^ d i := fun d hd => by
    obtain ⟨γ, hγ, e⟩ := isResidueAlgIndependent_valuation hv hW (mem_support_iff.1 hd)
    exact ⟨γ, hγ, by simp only [T, map_mul, map_prod, map_pow, e]⟩
  choose! γ hγ hT using hg
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => v (T d)) (support_nonempty.2 hP)
  have hsum : v (∑ d ∈ P.support, T d) = v (T d) := by
    refine v.map_sum_eq_of_lt hd ?_
    intro d' hd'
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hd'
    refine lt_of_le_of_ne (hmax d' hd'.1) fun e => hd'.2 ?_
    rw [hT _ hd'.1, hT _ hd] at e
    exact isValueIndependent_injective hx (hγ _ hd'.1) (hγ _ hd) e
  have heq : eval₂ (aeval W).toRingHom x P = ∑ d ∈ P.support, T d := by
    rw [MvPolynomial.eval₂_eq']; rfl
  intro h0
  rw [heq] at h0
  rw [h0, map_zero, hT _ hd] at hsum
  exact mul_ne_zero ((Valuation.ne_zero_iff vC).2 (hγ _ hd))
    (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff v).2 (hx.1 i))) hsum.symm

theorem sum_algebraMap_eval {r s : ℕ} (x : Fin r → L) (W : Fin s → L) (Q : MvPolynomial (Fin r ⊕ Fin s) C) :
    aeval (Sum.elim x W) Q = eval₂ (aeval W).toRingHom x (sumAlgEquiv C (Fin r) (Fin s) Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => rw [sumAlgEquiv_C_inl]; simp
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p n hp =>
    rcases n with i | j
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inl]; simp
    · rw [map_mul, map_mul, eval₂_mul, ← hp, sumAlgEquiv_X_inr]; simp

theorem algebraicIndependent_union (hv : ∀ a, v (algebraMap C L a) = vC a) {r s : ℕ} {x : Fin r → L} {W : Fin s → L}
    (hx : IsValueIndependent vC v x) (hW : IsResidueAlgIndependent vC v W) : AlgebraicIndependent C (Sum.elim x W) := by
  classical
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra hne
  have hP : sumAlgEquiv C (Fin r) (Fin s) Q ≠ 0 := fun h =>
    hne ((sumAlgEquiv C (Fin r) (Fin s)).injective (by rw [h, map_zero]))
  exact eval_ne_zero hv hx hW _ hP (by rw [← sum_algebraMap_eval, hQ])

theorem isValueIndependent_zero (x : Fin 0 → L) : IsValueIndependent vC v x :=
  ⟨fun i => i.elim0, fun _ _ _ _ => Subsingleton.elim _ _⟩

theorem isResidueAlgIndependent_zero (hv : ∀ a, v (algebraMap C L a) = vC a) (W : Fin 0 → L) : IsResidueAlgIndependent vC v W := by
  intro P _ ⟨d, hd⟩
  rw [MvPolynomial.eq_C_of_isEmpty P, aeval_C, hv, ← hd, Subsingleton.elim d 0]

theorem card_le (hv : ∀ a, v (algebraMap C L a) = vC a) {n : ℕ} (hn : Algebra.trdeg C L = n) {m l : ℕ}
    {x : Fin m → L} {W : Fin l → L} (hx : IsValueIndependent vC v x) (hW : IsResidueAlgIndependent vC v W) : m + l ≤ n := by
  have h := (algebraicIndependent_union hv hx hW).lift_cardinalMk_le_trdeg
  rw [hn] at h
  simp at h
  exact_mod_cast h

theorem trdeg_eq {n : ℕ} (h : HasTranscendenceBasisOfCard C L n) : Algebra.trdeg C L = n := by
  obtain ⟨b, hb⟩ := h
  have h1 := hb.lift_cardinalMk_eq_trdeg
  simp at h1
  exact h1.symm

theorem hasTranscendenceBasisOfCard_of {n : ℕ} (hn : Algebra.trdeg C L = n) : HasTranscendenceBasisOfCard C L n := by
  classical
  obtain ⟨S, hS⟩ := exists_isTranscendenceBasis C L
  have hfin : S.Finite := Cardinal.lt_aleph0_iff_set_finite.1
    (hS.cardinalMk_eq_trdeg.trans_lt (by rw [hn]; exact Cardinal.natCast_lt_aleph0))
  have := hfin.fintype
  have h1 : (Fintype.card S : Cardinal) = n := by rw [← Cardinal.mk_fintype, hS.cardinalMk_eq_trdeg, hn]
  have h2 : Fintype.card S = n := by exact_mod_cast h1
  exact ⟨_, hS.comp_equiv (Fintype.equivFinOfCardEq h2).symm⟩

theorem abhyankar_inequality (hv : ∀ a, v (algebraMap C L a) = vC a) [Algebra.EssFiniteType C L] :
    ∃ r s c : ℕ, IsRationalRank vC v r ∧ IsResidueFieldTrdeg vC v s ∧ HasTranscendenceBasisOfCard C L (r + s + c) ∧
      r = sSup {m | ∃ x : Fin m → L, IsValueIndependent vC v x} ∧ s = sSup {m | ∃ W : Fin m → L, IsResidueAlgIndependent vC v W} := by
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_aleph0 C L)
  set A : Set ℕ := {m | ∃ x : Fin m → L, IsValueIndependent vC v x} with hA
  set B : Set ℕ := {m | ∃ W : Fin m → L, IsResidueAlgIndependent vC v W} with hB
  have bA : BddAbove A := ⟨n, fun m ⟨x, hx⟩ => by
    have := card_le hv hn hx (isResidueAlgIndependent_zero hv (fun i => i.elim0)); omega⟩
  have bB : BddAbove B := ⟨n, fun m ⟨W, hW⟩ => by
    have := card_le hv hn (isValueIndependent_zero (fun i => i.elim0)) hW; omega⟩
  obtain ⟨x, hx⟩ : sSup A ∈ A := Nat.sSup_mem ⟨0, fun i => i.elim0, isValueIndependent_zero _⟩ bA
  obtain ⟨W, hW⟩ : sSup B ∈ B := Nat.sSup_mem ⟨0, fun i => i.elim0, isResidueAlgIndependent_zero hv _⟩ bB
  have hrs := card_le hv hn hx hW
  refine ⟨sSup A, sSup B, n - sSup A - sSup B, ⟨⟨x, hx⟩, fun ⟨x', hx'⟩ => ?_⟩,
    ⟨⟨W, hW⟩, fun ⟨W', hW'⟩ => ?_⟩, ?_, rfl, rfl⟩
  · have := le_csSup bA (show sSup A + 1 ∈ A from ⟨x', hx'⟩); omega
  · have := le_csSup bB (show sSup B + 1 ∈ B from ⟨W', hW'⟩); omega
  · have e : sSup A + sSup B + (n - sSup A - sSup B) = n := by omega
    rw [e]; exact hasTranscendenceBasisOfCard_of hn

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarInequality
