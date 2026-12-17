import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.AdmissibleAlgebra
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.DualDerivation
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.EulerOperator
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

open Matrix

variable {k L : Type*} [Field k] [Field L] [Algebra k L] {v : Valuation L ℝ≥0} {n : ℕ}

noncomputable def logDerivation (δ : Fin n → Derivation k L L) (τ : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun j l => δ j (τ l) / τ l

theorem valuation_det_le (A : Matrix (Fin n) (Fin n) L) (M : ℝ≥0) (h : ∀ j l, v (A j l) ≤ M) :
    v A.det ≤ M ^ n := by
  rw [Matrix.det_apply]
  refine v.map_sum_le (fun σ _ => ?_)
  have hsign : v (Equiv.Perm.sign σ • ∏ i, A (σ i) i) = v (∏ i, A (σ i) i) := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, map_prod]
  calc ∏ i, v (A (σ i) i) ≤ ∏ _i : Fin n, M := Finset.prod_le_prod' (fun i _ => h _ _)
    _ = M ^ n := by simp

theorem logDerivative_update (δ : Fin n → Derivation k L L) (τ : Fin n → L) (i : Fin n) (h : L) :
    (logDerivation δ τ).updateCol i (fun j => δ j h / h) = logDerivation δ (Function.update τ i h) := by
  ext j l
  by_cases hl : l = i
  · subst hl; simp [logDerivation]
  · simp [logDerivation, hl]

theorem exists_near_iSup [CharZero k]
    (hthick : ∀ D : Derivation k L L, ∃ M : ℝ≥0, ∀ g, v (D g) ≤ M * v g) (s : Fin n → L)
    (hs : IsTranscendenceBasis k s) {E : ℝ≥0} (hE : 1 < E) :
    ∃ (τ : Fin n → L) (d : Fin n → Derivation k L L), (∀ l, τ l ≠ 0) ∧
      (∀ i l, d i (τ l) = if i = l then τ l else 0) ∧ ∀ i h, v (d i h) ≤ E * v h := by
  obtain ⟨δ, hδ⟩ := exists_dual_derivation s hs
  choose M hM using fun j => hthick (δ j)
  have hA : ∀ τ : Fin n → L, (∀ l, τ l ≠ 0) → ∀ j l, v (logDerivation δ τ j l) ≤ Finset.univ.sup M :=
    fun τ hτ j l => by
    have h1 : 0 < v (τ l) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 (hτ l))
    change v (δ j (τ l) / τ l) ≤ _
    rw [map_div₀, div_le_iff₀ h1]
    exact (hM j (τ l)).trans (mul_le_mul_left (Finset.le_sup (Finset.mem_univ j)) _)
  let S : Set ℝ≥0 := {r | ∃ τ : Fin n → L, (∀ l, τ l ≠ 0) ∧ v (logDerivation δ τ).det = r}
  have hbdd : BddAbove S := ⟨Finset.univ.sup M ^ n, by
    rintro _ ⟨τ, hτ, rfl⟩
    exact valuation_det_le _ _ (hA τ hτ)⟩
  have hs0 : ∀ l, s l ≠ 0 := fun l => hs.1.ne_zero l
  have hdiag : logDerivation δ s = Matrix.diagonal (fun l => (s l)⁻¹) := by
    ext j l
    change δ j (s l) / s l = _
    rw [hδ, Matrix.diagonal_apply]
    split_ifs with h
    · rw [h, one_div]
    · rw [zero_div]
  have hdet_s : (logDerivation δ s).det ≠ 0 := by
    rw [hdiag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 (fun l _ => inv_ne_zero (hs0 l))
  have hpos : 0 < sSup S := lt_of_lt_of_le (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 hdet_s))
    (le_csSup hbdd ⟨s, hs0, rfl⟩)
  obtain ⟨_, ⟨τ, hτ0, rfl⟩, hr⟩ := exists_lt_of_lt_csSup (s := S) ⟨_, s, hs0, rfl⟩
    (div_lt_self hpos hE)
  have hvdet : 0 < v (logDerivation δ τ).det := lt_of_le_of_lt zero_le hr
  have hdet : (logDerivation δ τ).det ≠ 0 := (Valuation.ne_zero_iff v).1 hvdet.ne'
  have hd : ∀ i x, (∑ j, ((logDerivation δ τ)⁻¹ i j) • δ j) x = ∑ j, (logDerivation δ τ)⁻¹ i j * δ j x :=
    fun i x => by
    rw [derivation_sum_apply]; rfl
  refine ⟨τ, fun i => ∑ j, ((logDerivation δ τ)⁻¹ i j) • δ j, hτ0, fun i l => ?_, fun i h => ?_⟩
  · have h1 : ∀ j, (logDerivation δ τ)⁻¹ i j * δ j (τ l) = ((logDerivation δ τ)⁻¹ i j * logDerivation δ τ j l) * τ l :=
      fun j => by
      change _ = ((logDerivation δ τ)⁻¹ i j * (δ j (τ l) / τ l)) * τ l
      rw [mul_assoc, div_mul_cancel₀ _ (hτ0 l)]
    rw [hd, Finset.sum_congr rfl (fun j _ => h1 j), ← Finset.sum_mul, ← Matrix.mul_apply,
      Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_apply]
    split_ifs <;> simp
  · by_cases hh : h = 0
    · simp [hh]
    have h1 : ∑ j, (logDerivation δ τ)⁻¹ i j * δ j h =
        h * ((logDerivation δ τ).det⁻¹ * (logDerivation δ (Function.update τ i h)).det) := by
      rw [← logDerivative_update, ← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.inv_def,
        Ring.inverse_eq_inv', Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [Matrix.smul_apply, smul_eq_mul]
      field_simp
    have h2 : v (logDerivation δ (Function.update τ i h)).det ≤ sSup S :=
      le_csSup hbdd ⟨_, fun l => by
        by_cases hl : l = i
        · subst hl; simpa using hh
        · simpa [hl] using hτ0 l, rfl⟩
    have h3 : sSup S ≤ E * v (logDerivation δ τ).det := by
      have := (div_lt_iff₀ (lt_trans one_pos hE)).1 hr
      rw [mul_comm]; exact this.le
    rw [hd, h1, map_mul, map_mul, map_inv₀, mul_comm]
    gcongr
    rw [inv_mul_le_iff₀ hvdet, mul_comm]
    exact h2.trans h3

theorem exists_good_element [CharZero k] {vC : Valuation k ℝ≥0}
    (hthick : ∀ D : Derivation k L L, ∃ M : ℝ≥0, ∀ g, v (D g) ≤ M * v g) (s : Fin n → L)
    (hs : IsTranscendenceBasis k s) (hext : ∀ a : k, v (algebraMap k L a) = vC a)
    (hd : ∀ a b : ℝ≥0, 0 < a → a < b → ∃ γ : k, a < vC γ ∧ vC γ < b) {E : ℝ≥0} (hE : 1 < E) :
    ∃ (t : Fin n → L) (d : Fin n → Derivation k L L), AdmissibleAlgebraData v t E d ∧ IsTranscendenceBasis k t := by
  obtain ⟨τ, d, hτ0, hdual, hb⟩ := exists_near_iSup hthick s hs hE
  have hE0 : 0 < E := lt_trans one_pos hE
  have hv : ∀ l, 0 < v (τ l) := fun l => pos_iff_ne_zero.2 ((Valuation.ne_zero_iff v).2 (hτ0 l))
  have hγ : ∀ l, ∃ γ : k, (E * v (τ l))⁻¹ < vC γ ∧ vC γ < (v (τ l))⁻¹ := fun l =>
    hd _ _ (inv_pos.2 (mul_pos hE0 (hv l)))
      ((inv_lt_inv₀ (mul_pos hE0 (hv l)) (hv l)).2 (lt_mul_of_one_lt_left (hv l) hE))
  choose γ hγ1 hγ2 using hγ
  have hvt : ∀ l, v (γ l • τ l) = vC (γ l) * v (τ l) := fun l => by
    rw [Algebra.smul_def, map_mul, hext]
  have hdual' : ∀ i j, d i (γ j • τ j) = if i = j then γ j • τ j else 0 := fun i j => by
    rw [Derivation.map_smul, hdual]; split_ifs <;> simp
  have hγ0 : ∀ l, γ l ≠ 0 := fun l h => by
    have := hγ1 l
    rw [h, map_zero] at this
    exact not_lt_zero this
  have hind : AlgebraicIndependent k (fun l => γ l • τ l) :=
    algebraicIndependent_of_dual hdual' (fun j => smul_ne_zero (hγ0 j) (hτ0 j))
  have hT : IsTranscendenceBasis k (fun l => γ l • τ l) :=
    hind.isTranscendenceBasis_of_lift_trdeg_le_of_finite hs.lift_cardinalMk_eq_trdeg.ge
  refine ⟨fun l => γ l • τ l, d, ⟨hE.le, hind, fun h => hT.isAlgebraic.isAlgebraic h, fun l => ?_,
    fun l => ?_, hdual', hb⟩, hT⟩
  · rw [hvt]
    calc vC (γ l) * v (τ l) ≤ (v (τ l))⁻¹ * v (τ l) := mul_le_mul_left (hγ2 l).le _
      _ = 1 := inv_mul_cancel₀ (hv l).ne'
  · rw [hvt]
    have := (inv_lt_iff_one_lt_mul₀ (mul_pos hE0 (hv l))).1 (hγ1 l)
    calc 1 ≤ vC (γ l) * (E * v (τ l)) := this.le
      _ = E * (vC (γ l) * v (τ l)) := by ring

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
