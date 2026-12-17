import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ResidueLift
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarIndependence.ValueIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.ResidueAlgebraicIndependence
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarInequality.AbhyankarInequality
open IntermediateField MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω)

noncomputable def liftingContext {s : ℕ} (W : Fin s → Ω) : Subfield (residueFieldKaehler w) :=
  Subfield.closure ((residueFieldAt w (⊥ : IntermediateField C Ω) : Set (residueFieldKaehler w)) ∪ Set.range fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l))

variable {w C}

lemma residue_coeff_mem {s : ℕ} (W : Fin s → Ω) (c : C) (hc : w (c : Ω) ≤ 1) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (c : Ω) ∈ liftingContext w C W :=
  Subfield.subset_closure (Or.inl (Subfield.subset_closure
    ⟨(c : Ω), ⟨(⊥ : IntermediateField C Ω).algebraMap_mem c, hc⟩, rfl⟩))

lemma residue_mem_residueSubfield {s : ℕ} (W : Fin s → Ω) (l : Fin s) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l) ∈ liftingContext w C W :=
  Subfield.subset_closure (Or.inr ⟨l, rfl⟩)

lemma residue_eval_mem {s : ℕ} (W : Fin s → Ω) (hW : ∀ l, w (W l) ≤ 1) (Q : MvPolynomial (Fin s) C)
    (hQ : ∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (evalWeight C W Q) ∈ liftingContext w C W := by
  have h := (TameExtensionCompatibility.ResidueReduction.residue_aeval_generators hW Q hQ).2
  change TameExtensionCompatibility.ResidueReduction.residueMap w (evalWeight C W Q) ∈ liftingContext w C W
  rw [h]
  exact Subfield.sum_mem _ fun d _ => Subfield.mul_mem _ (residue_coeff_mem W _ (hQ d))
    (Subfield.prod_mem _ fun l _ => Subfield.pow_mem _ (residue_mem_residueSubfield W l) _)

lemma residue_eq_of_valuation_sub_lt {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) (h : w (a - b) < 1) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a = Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w b := by
  have h1 : TameExtensionCompatibility.ResidueReduction.residueMap w (a - b) = 0 := (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff (w.map_sub_le ha hb)).2 h
  rw [TameExtensionCompatibility.ResidueReduction.residue_sub ha hb, sub_eq_zero] at h1
  exact h1

lemma exists_normalized_polynomial {s : ℕ} (Q : MvPolynomial (Fin s) C) (hQ : Q ≠ 0) :
    ∃ γ : C, γ ≠ 0 ∧ ∃ Q' : MvPolynomial (Fin s) C, (∀ d, w ((Q'.coeff d : C) : Ω) ≤ 1) ∧
      (∃ d, w ((Q'.coeff d : C) : Ω) = 1) ∧ Q = MvPolynomial.C γ * Q' := by
  classical
  obtain ⟨d, hd, hmax⟩ := Q.support.exists_max_image (fun e => w ((Q.coeff e : C) : Ω)) (support_nonempty.2 hQ)
  have hγ : Q.coeff d ≠ 0 := mem_support_iff.1 hd
  have hγ' : w ((Q.coeff d : C) : Ω) ≠ 0 := (Valuation.ne_zero_iff w).2 (by exact_mod_cast hγ)
  refine ⟨Q.coeff d, hγ, MvPolynomial.C (Q.coeff d)⁻¹ * Q, fun e => ?_, ⟨d, ?_⟩, ?_⟩
  · rw [coeff_C_mul]; push_cast; rw [map_mul, map_inv₀]
    by_cases he : e ∈ Q.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 hγ')).2 (hmax e he)
    · rw [notMem_support_iff.1 he]; simp
  · rw [coeff_C_mul]; push_cast; rw [map_mul, map_inv₀, inv_mul_cancel₀ hγ']
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hγ, map_one, one_mul]

variable {r s : ℕ} {x : Fin r → Ω} {W : Fin s → Ω}

lemma gaussValuation_eq_of_normalized
    (hx : (∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0)
    (hW : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1)
    (P : MvPolynomial (Fin r) (MvPolynomial (Fin s) C)) (hP : P ≠ 0) :
    ∃ (γ : C) (d : Fin r →₀ ℕ), γ ≠ 0 ∧
      w (eval₂ (aeval W).toRingHom x P / ((γ : Ω) * ∏ i, x i ^ d i)) = 1 ∧
      Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (eval₂ (aeval W).toRingHom x P / ((γ : Ω) * ∏ i, x i ^ d i)) ∈ liftingContext w C W := by
  classical
  have hW1 : ∀ l, w (W l) ≤ 1 := fun l => (valuation_eq_one_of_residue w hW l).le
  have hX : ∀ d : Fin r →₀ ℕ, (∏ i, x i ^ d i) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.1 i)
  have hN : ∀ d ∈ P.support, ∃ γ : C, γ ≠ 0 ∧ ∃ Q' : MvPolynomial (Fin s) C,
      (∀ e, w ((Q'.coeff e : C) : Ω) ≤ 1) ∧ (∃ e, w ((Q'.coeff e : C) : Ω) = 1) ∧
      P.coeff d = MvPolynomial.C γ * Q' := fun d hd => exists_normalized_polynomial _ (mem_support_iff.1 hd)
  choose! γ hγ Q' hQ1 hQ2 hQe using hN
  let T : (Fin r →₀ ℕ) → Ω := fun d => aeval W (P.coeff d) * ∏ i, x i ^ d i
  have hT : ∀ d ∈ P.support, T d = (γ d : Ω) * evalWeight C W (Q' d) * ∏ i, x i ^ d i := fun d hd => by
    simp only [T, hQe d hd, map_mul, aeval_C]; rfl
  have hu : ∀ d ∈ P.support, w (evalWeight C W (Q' d)) = 1 := fun d hd => hW _ (hQ1 d hd) (hQ2 d hd)
  have hwT : ∀ d ∈ P.support, w (T d) = w (γ d : Ω) * ∏ i, w (x i) ^ d i := fun d hd => by
    rw [hT d hd, map_mul, map_mul, hu d hd, mul_one, map_prod]; simp only [map_pow]
  obtain ⟨d, hd, hmax⟩ := P.support.exists_max_image (fun d => w (T d)) (support_nonempty.2 hP)
  have hγ0 : (γ d : Ω) ≠ 0 := by exact_mod_cast hγ d hd
  set m : Ω := (γ d : Ω) * ∏ i, x i ^ d i with hm
  have hm0 : m ≠ 0 := mul_ne_zero hγ0 (hX d)
  have hwm : w m ≠ 0 := (Valuation.ne_zero_iff w).2 hm0
  have hwmT : w m = w (T d) := by
    rw [hwT d hd, hm, map_mul, map_prod]; simp only [map_pow]
  have hz : eval₂ (aeval W).toRingHom x P = m * evalWeight C W (Q' d) + ∑ e ∈ P.support.erase d, T e := by
    rw [MvPolynomial.eval₂_eq', ← Finset.add_sum_erase _ _ hd]
    congr 1
    change T d = _
    rw [hT d hd]; ring
  have hlt : w (∑ e ∈ P.support.erase d, T e) < w m := by
    refine Valuation.map_sum_lt w hwm fun e he => ?_
    have he' := Finset.mem_of_mem_erase he
    rw [hwmT]
    refine lt_of_le_of_ne (hmax e he') fun h => Finset.ne_of_mem_erase he ?_
    rw [hwT e he', hwT d hd] at h
    exact AbhyankarInequality.isValueIndependent_injective (vC := restrictChart w C) (v := w) hx (hγ e he') (hγ d hd) h
  refine ⟨γ d, d, hγ d hd, ?_⟩
  have hq : eval₂ (aeval W).toRingHom x P / m - evalWeight C W (Q' d) = (∑ e ∈ P.support.erase d, T e) / m := by
    rw [hz, add_div, mul_div_cancel_left₀ _ hm0]; ring
  have hsm : w (eval₂ (aeval W).toRingHom x P / m - evalWeight C W (Q' d)) < 1 := by
    rw [hq, map_div₀]; exact (div_lt_one (zero_lt_iff.2 hwm)).2 hlt
  have h1 : w (eval₂ (aeval W).toRingHom x P / m) = 1 := by
    have := Valuation.map_eq_of_sub_lt w (by rw [hu d hd]; exact hsm)
    rw [this, hu d hd]
  refine ⟨h1, ?_⟩
  rw [residue_eq_of_valuation_sub_lt h1.le (hu d hd).le hsm]
  exact residue_eval_mem W hW1 _ (hQ1 d hd)

theorem residue_mem_adjoin
    (hx : (∀ i, x i ≠ 0) ∧ ∀ (a : Fin r → ℤ) (γ : C), γ ≠ 0 → ∏ i, w (x i) ^ a i = w (γ : Ω) → a = 0)
    (hW : ∀ Q : MvPolynomial (Fin s) C, (∀ d, w ((Q.coeff d : C) : Ω) ≤ 1) →
      (∃ d, w ((Q.coeff d : C) : Ω) = 1) → w (evalWeight C W Q) = 1)
    (z : Ω) (hz : z ∈ adjoin C (Set.range x ∪ Set.range W)) (hz1 : w z ≤ 1) : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w z ∈ liftingContext w C W := by
  classical
  have h0 : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (0 : Ω) ∈ liftingContext w C W := by
    rw [residue_eq_zero_of_lt w (by simp)]; exact Subfield.zero_mem _
  rw [mem_adjoin_iff_div, ← Set.Sum.elim_range, Algebra.adjoin_range_eq_range_aeval] at hz
  obtain ⟨a, ⟨Qa, rfl⟩, b, ⟨Qb, rfl⟩, rfl⟩ := hz
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hz1 ⊢
  rw [AbhyankarInequality.sum_algebraMap_eval, AbhyankarInequality.sum_algebraMap_eval] at hz1 ⊢
  set Pa := sumAlgEquiv C (Fin r) (Fin s) Qa
  set Pb := sumAlgEquiv C (Fin r) (Fin s) Qb
  by_cases ha : Pa = 0
  · rw [ha, eval₂_zero, zero_div]; exact h0
  by_cases hb : Pb = 0
  · rw [hb, eval₂_zero, div_zero]; exact h0
  obtain ⟨γa, da, hγa, hwa, hra⟩ := gaussValuation_eq_of_normalized hx hW Pa ha
  obtain ⟨γb, db, hγb, hwb, hrb⟩ := gaussValuation_eq_of_normalized hx hW Pb hb
  set A := eval₂ (aeval W).toRingHom x Pa
  set B := eval₂ (aeval W).toRingHom x Pb
  set ma : Ω := (γa : Ω) * ∏ i, x i ^ da i
  set mb : Ω := (γb : Ω) * ∏ i, x i ^ db i
  have hX : ∀ d : Fin r →₀ ℕ, (∏ i, x i ^ d i) ≠ 0 := fun d =>
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hx.1 i)
  have hma : ma ≠ 0 := mul_ne_zero (by exact_mod_cast hγa) (hX da)
  have hmb : mb ≠ 0 := mul_ne_zero (by exact_mod_cast hγb) (hX db)
  have hB0 : B / mb ≠ 0 := by intro h; rw [h, map_zero] at hwb; exact zero_ne_one hwb
  have hsplit : A / B = (A / ma) * (B / mb)⁻¹ * (ma / mb) := by
    have hB : B ≠ 0 := by intro h; apply hB0; rw [h, zero_div]
    field_simp
  have hwz : w (A / B) = w (ma / mb) := by
    rw [hsplit, map_mul, map_mul, map_inv₀, hwa, hwb]; simp
  rcases lt_or_eq_of_le (hwz ▸ hz1) with hlt | heq
  · rw [residue_eq_zero_of_lt w (hwz ▸ hlt)]; exact Subfield.zero_mem _
  have hd : da = db := by
    have : w ma = w mb := by
      rw [map_div₀] at heq; exact (div_eq_one_iff_eq ((Valuation.ne_zero_iff w).2 hmb)).1 heq
    simp only [ma, mb, map_mul, map_prod, map_pow] at this
    exact AbhyankarInequality.isValueIndependent_injective (vC := restrictChart w C) (v := w) hx hγa hγb this
  have hq : ma / mb = ((γa / γb : C) : Ω) := by
    simp only [ma, mb, hd]; push_cast
    rw [mul_div_mul_right _ _ (hX db)]
  have hwq : w ((γa / γb : C) : Ω) = 1 := by rw [← hq, heq]
  rw [hsplit, hq]
  have hi : w (B / mb)⁻¹ = 1 := by rw [map_inv₀, hwb, inv_one]
  change TameExtensionCompatibility.ResidueReduction.residueMap w _ ∈ liftingContext w C W
  rw [TameExtensionCompatibility.ResidueReduction.residue_mul (by rw [map_mul, hwa, hi, one_mul]) hwq.le, TameExtensionCompatibility.ResidueReduction.residue_mul hwa.le hi.le,
    TameExtensionCompatibility.ResidueReduction.residue_inv hwb]
  exact Subfield.mul_mem _ (Subfield.mul_mem _ hra (Subfield.inv_mem _ hrb)) (residue_coeff_mem W _ hwq.le)

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
