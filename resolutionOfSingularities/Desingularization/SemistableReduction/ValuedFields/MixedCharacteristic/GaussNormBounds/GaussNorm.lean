import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.LocalUniformizationReduction.ResidueFieldExtension
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
open Desingularization.SemistableReduction.RegularModels Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.LocalUniformizationReduction

def modelShape {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) {r s : ℕ}
    (x : Fin r → Ω) (W : Fin s → Ω) : Prop :=
  ((∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0) ∧
  (∀ P : MvPolynomial (Fin s) C, (∀ d, w ((P.coeff d : C) : Ω) ≤ 1) → (∃ d, w ((P.coeff d : C) : Ω) = 1) →
    w (evalWeight C W P) = 1) ∧ True

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω}

theorem gaussNorm_eq (hsh : modelShape w C x W) {A : MvPolynomial (Fin s) C} (hA : A ≠ 0) :
    ∃ γ : C, γ ≠ 0 ∧ ∃ A1 : MvPolynomial (Fin s) C, (∀ d, w ((A1.coeff d : C) : Ω) ≤ 1) ∧
      w (evalWeight C W A1) = 1 ∧ A = MvPolynomial.C γ * A1 := by
  classical
  obtain ⟨d, hd, hmax⟩ := A.support.exists_max_image (fun e => w ((A.coeff e : C) : Ω))
    (MvPolynomial.support_nonempty.2 hA)
  have hγ : A.coeff d ≠ 0 := MvPolynomial.mem_support_iff.1 hd
  have hγ' : w ((A.coeff d : C) : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (by exact_mod_cast hγ)
  have hle : ∀ e, w ((A.coeff e : C) : Ω) ≤ w ((A.coeff d : C) : Ω) := fun e => by
    by_cases he : e ∈ A.support
    · exact hmax e he
    · rw [MvPolynomial.notMem_support_iff.1 he]; simp
  refine ⟨A.coeff d, hγ, MvPolynomial.C (A.coeff d)⁻¹ * A, fun e => ?_, ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul]; push_cast; rw [map_mul, map_inv₀]
    exact inv_mul_le_one_of_le₀ (hle e) zero_le
  · refine hsh.2.1 _ (fun e => ?_) ⟨d, ?_⟩
    · rw [MvPolynomial.coeff_C_mul]; push_cast; rw [map_mul, map_inv₀]
      exact inv_mul_le_one_of_le₀ (hle e) zero_le
    · rw [MvPolynomial.coeff_C_mul]; push_cast; rw [map_mul, map_inv₀, inv_mul_cancel₀ hγ']
  · rw [← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hγ, MvPolynomial.C_1, one_mul]

theorem isDominant (hsh : modelShape w C x W) (F : MvPolynomial (Fin r) (MvPolynomial (Fin s) C)) (hF : F ≠ 0) :
    ∃ d : Fin r →₀ ℕ, F.coeff d ≠ 0 ∧
      w (MvPolynomial.eval₂ (MvPolynomial.aeval W).toRingHom x F -
        MvPolynomial.aeval W (F.coeff d) * ∏ i, x i ^ d i) <
      w (MvPolynomial.aeval W (F.coeff d) * ∏ i, x i ^ d i) := by
  classical
  let T : (Fin r →₀ ℕ) → Ω := fun d => MvPolynomial.aeval W (F.coeff d) * ∏ i, x i ^ d i
  have hg : ∀ d ∈ F.support, ∃ γ : C, γ ≠ 0 ∧ w (T d) = w (algebraMap C Ω γ) * ∏ i, w (x i) ^ d i := fun d hd => by
    obtain ⟨γ, hγ, A1, -, hA1w, hA⟩ := gaussNorm_eq hsh (MvPolynomial.mem_support_iff.1 hd)
    have hev : MvPolynomial.aeval W (F.coeff d) = algebraMap C Ω γ * evalWeight C W A1 := by
      rw [hA, map_mul, MvPolynomial.aeval_C]; rfl
    exact ⟨γ, hγ, by simp only [T, map_mul, hev, hA1w, mul_one, map_prod, map_pow]⟩
  choose! γ hγ hT using hg
  obtain ⟨d, hd, hmax⟩ := F.support.exists_max_image (fun d => w (T d)) (MvPolynomial.support_nonempty.2 hF)
  have hTd : w (T d) ≠ 0 := by
    rw [hT d hd]
    exact mul_ne_zero ((Valuation.ne_zero_iff w).2 ((_root_.map_ne_zero _).2 (hγ d hd)))
      (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff w).2 (hsh.1.1 i)))
  refine ⟨d, MvPolynomial.mem_support_iff.1 hd, ?_⟩
  have heq : MvPolynomial.eval₂ (MvPolynomial.aeval W).toRingHom x F = ∑ e ∈ F.support, T e := by
    rw [MvPolynomial.eval₂_eq']; rfl
  rw [heq, ← Finset.sum_erase_add _ _ hd, add_sub_cancel_right]
  refine w.map_sum_lt hTd fun e he => ?_
  have he' := Finset.mem_erase.1 he
  refine lt_of_le_of_ne (hmax e he'.2) fun h => he'.1 ?_
  rw [hT _ he'.2, hT _ hd] at h
  exact AbhyankarInequality.isValueIndependent_injective (vC := w.comap (algebraMap C Ω)) hsh.1 (hγ _ he'.2) (hγ _ hd) h

end

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {C : Subfield Ω} {r s : ℕ}
  {x : Fin r → Ω} {W : Fin s → Ω}

theorem gaussNorm_of_isAlgClosedNontrivialCountableValued (hsh : modelShape w C x W) {c : Ω} (hc : c ∈ InitialDivisor C x W) (hc1 : w c = 1) :
    ∃ Q D : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
      w (evalWeight C W D) = 1 ∧ w (c - evalWeight C W Q / evalWeight C W D) < 1 := by
  classical
  have hc0 : c ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hc
  rw [← Set.Sum.elim_range, Algebra.adjoin_range_eq_range_aeval] at ha hb
  obtain ⟨Na, rfl⟩ := ha
  obtain ⟨Nb, rfl⟩ := hb
  change w (MvPolynomial.aeval (Sum.elim x W) Na / MvPolynomial.aeval (Sum.elim x W) Nb) = 1 at hc1
  change MvPolynomial.aeval (Sum.elim x W) Na / MvPolynomial.aeval (Sum.elim x W) Nb ≠ 0 at hc0
  change ∃ Q D : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) ∧ (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧
      w (evalWeight C W D) = 1 ∧ w (MvPolynomial.aeval (Sum.elim x W) Na / MvPolynomial.aeval (Sum.elim x W) Nb -
        evalWeight C W Q / evalWeight C W D) < 1
  simp only [AbhyankarInequality.sum_algebraMap_eval] at hc1 hc0 ⊢
  set FN := MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) Na
  set FD := MvPolynomial.sumAlgEquiv C (Fin r) (Fin s) Nb
  set a := MvPolynomial.eval₂ (MvPolynomial.aeval W).toRingHom x FN
  set b := MvPolynomial.eval₂ (MvPolynomial.aeval W).toRingHom x FD
  have ha0 : a ≠ 0 := fun h => hc0 (by rw [h, zero_div])
  have hb0 : b ≠ 0 := fun h => hc0 (by rw [h, div_zero])
  have hFN : FN ≠ 0 := fun h => ha0 (by simp [a, h])
  have hFD : FD ≠ 0 := fun h => hb0 (by simp [b, h])
  obtain ⟨dN, hAN, hN⟩ := isDominant hsh FN hFN
  obtain ⟨dD, hAD, hD⟩ := isDominant hsh FD hFD
  obtain ⟨γA, hγA, A1, hA1, hA1w, hA⟩ := gaussNorm_eq hsh hAN
  obtain ⟨γB, hγB, B1, hB1, hB1w, hB⟩ := gaussNorm_eq hsh hAD
  set TN := MvPolynomial.aeval W (FN.coeff dN) * ∏ i, x i ^ dN i
  set TD := MvPolynomial.aeval W (FD.coeff dD) * ∏ i, x i ^ dD i
  have hevA : MvPolynomial.aeval W (FN.coeff dN) = algebraMap C Ω γA * evalWeight C W A1 := by
    rw [hA, map_mul, MvPolynomial.aeval_C]; rfl
  have hevB : MvPolynomial.aeval W (FD.coeff dD) = algebraMap C Ω γB * evalWeight C W B1 := by
    rw [hB, map_mul, MvPolynomial.aeval_C]; rfl
  have hwTN : w TN = w (algebraMap C Ω γA) * ∏ i, w (x i) ^ dN i := by
    simp only [TN, map_mul, hevA, hA1w, mul_one, map_prod, map_pow]
  have hwTD : w TD = w (algebraMap C Ω γB) * ∏ i, w (x i) ^ dD i := by
    simp only [TD, map_mul, hevB, hB1w, mul_one, map_prod, map_pow]
  have hwa : w a = w TN := Valuation.map_eq_of_sub_lt w hN
  have hwb : w b = w TD := Valuation.map_eq_of_sub_lt w hD
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).2 hb0
  have hab : w a = w b := by
    rw [map_div₀] at hc1
    exact (div_eq_one_iff_eq hb').1 hc1
  have hdd : dN = dD := AbhyankarInequality.isValueIndependent_injective (vC := w.comap (algebraMap C Ω)) hsh.1 hγA hγB
    (by have h := hab; rw [hwa, hwb, hwTN, hwTD] at h; exact h)
  subst hdd
  have hx0 : ∏ i, x i ^ dN i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hsh.1.1 i)
  have hP0 : w (∏ i, x i ^ dN i) ≠ 0 := (Valuation.ne_zero_iff w).2 hx0
  have hγw : w (algebraMap C Ω γA) = w (algebraMap C Ω γB) := by
    have h := hab
    rw [hwa, hwb, hwTN, hwTD] at h
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ ((Valuation.ne_zero_iff w).2 (hsh.1.1 i))) h
  have hTD0 : w TD ≠ 0 := by rw [← hwb]; exact hb'
  have hTNTD : w TN = w TD := by rw [← hwa, ← hwb, hab]
  have hTDpos : 0 < w TD := pos_iff_ne_zero.2 hTD0
  have hTD0' : TD ≠ 0 := (Valuation.ne_zero_iff w).1 hTD0
  have key : w (a / b - TN / TD) < 1 := by
    have e : a / b - TN / TD = ((a - TN) * TD - (b - TD) * TN) / (b * TD) := by field_simp; ring
    rw [e, map_div₀, map_mul, hwb, div_lt_one (mul_pos hTDpos hTDpos)]
    refine lt_of_le_of_lt (w.map_sub _ _) (max_lt ?_ ?_)
    · rw [map_mul]
      have h1 := mul_lt_mul_of_pos_right hN hTDpos
      rwa [hTNTD] at h1
    · rw [map_mul, hTNTD]; exact mul_lt_mul_of_pos_right hD hTDpos
  have hγB' : algebraMap C Ω γB ≠ 0 := (_root_.map_ne_zero _).2 hγB
  have hB1' : evalWeight C W B1 ≠ 0 := fun h => by rw [h, map_zero] at hB1w; exact zero_ne_one hB1w
  have hwγ : w (algebraMap C Ω γB) ≠ 0 := (Valuation.ne_zero_iff w).2 hγB'
  have hC : ∀ g : C, evalWeight C W (MvPolynomial.C g) = algebraMap C Ω g := fun g => by simp [evalWeight]
  have hq : evalWeight C W (MvPolynomial.C (γA / γB) * A1) / evalWeight C W B1 = TN / TD := by
    rw [map_mul, hC, map_div₀]
    simp only [TN, TD, hevA, hevB]
    field_simp
  refine ⟨MvPolynomial.C (γA / γB) * A1, B1, fun d => ?_, hB1, hB1w, by rw [hq]; exact key⟩
  change w (algebraMap C Ω ((MvPolynomial.C (γA / γB) * A1).coeff d)) ≤ 1
  rw [MvPolynomial.coeff_C_mul, map_mul, map_div₀, map_mul, map_div₀, hγw, div_self hwγ, one_mul]
  exact hA1 d

theorem valuation_eq_valuation (hsh : modelShape w C x W) (l : Fin s) : w (W l) = 1 := by
  classical
  have h := hsh.2.1 (MvPolynomial.X l) (fun d => by
      rw [MvPolynomial.coeff_X']
      split_ifs <;> simp)
    ⟨Finsupp.single l 1, by rw [MvPolynomial.coeff_X]; simp⟩
  simpa [evalWeight] using h

theorem gaussNorm_eq_one_of_isAlgClosedNontrivialCountableValued (hsh : modelShape w C x W) {c : Ω} (hc : c ∈ InitialDivisor C x W) (hc1 : w c ≤ 1) :
    ∃ Q D : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) ∧
      (∀ d, w ((D.coeff d : C) : Ω) ≤ 1) ∧ w (evalWeight C W D) = 1 ∧ w (c - evalWeight C W Q / evalWeight C W D) < 1 := by
  classical
  rcases lt_or_eq_of_le hc1 with hlt | heq
  · exact ⟨0, 1, by simp, fun d => by rw [MvPolynomial.coeff_one]; split_ifs <;> simp,
      by simp [evalWeight], by simpa using hlt⟩
  · exact gaussNorm_of_isAlgClosedNontrivialCountableValued hsh hc heq

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ShapeInvariance
