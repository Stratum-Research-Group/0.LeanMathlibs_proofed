import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.ValuationsOnLines.Defs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup

variable {E : Type u} [Field E] (vE : Valuation E ℝ≥0)

def SemistableReductionCriterion (r : ℝ≥0) (P : E → E → Prop) : Prop :=
  ∃ B b : E, r < vE B ∧ 0 < vE b ∧ vE b < r ∧
    ∀ c c' : E, r < vE c → vE c ≤ vE B → vE b ≤ vE c' → vE c' < r → P c c'

variable {vE}

theorem SemistableReductionCriterion.mono {r : ℝ≥0} {P Q : E → E → Prop} (h : SemistableReductionCriterion vE r P) (hPQ : ∀ c c', P c c' → Q c c') : SemistableReductionCriterion vE r Q := by
  obtain ⟨B, b, h1, h2, h3, H⟩ := h
  exact ⟨B, b, h1, h2, h3, fun c c' a1 a2 a3 a4 => hPQ c c' (H c c' a1 a2 a3 a4)⟩

theorem SemistableReductionCriterion.and {r : ℝ≥0} {P Q : E → E → Prop} (hP : SemistableReductionCriterion vE r P) (hQ : SemistableReductionCriterion vE r Q) :
    SemistableReductionCriterion vE r fun c c' => P c c' ∧ Q c c' := by
  obtain ⟨B1, b1, h1, h2, h3, H1⟩ := hP
  obtain ⟨B2, b2, g1, g2, g3, H2⟩ := hQ
  obtain ⟨B, hB1, hB2, hB⟩ : ∃ B : E, vE B ≤ vE B1 ∧ vE B ≤ vE B2 ∧ r < vE B := by
    rcases le_total (vE B1) (vE B2) with h | h
    · exact ⟨B1, le_rfl, h, h1⟩
    · exact ⟨B2, h, le_rfl, g1⟩
  obtain ⟨b, hb1, hb2, hb, hb'⟩ : ∃ b : E, vE b1 ≤ vE b ∧ vE b2 ≤ vE b ∧ 0 < vE b ∧ vE b < r := by
    rcases le_total (vE b1) (vE b2) with h | h
    · exact ⟨b2, h, le_rfl, g2, g3⟩
    · exact ⟨b1, le_rfl, h, h2, h3⟩
  exact ⟨B, b, hB, hb, hb', fun c c' a1 a2 a3 a4 =>
    ⟨H1 c c' a1 (a2.trans hB1) (hb1.trans a3) a4, H2 c c' a1 (a2.trans hB2) (hb2.trans a3) a4⟩⟩

theorem SemistableReductionCriterion.finset {ι : Type*} [DecidableEq ι] (s : Finset ι) {r : ℝ≥0} {P : ι → E → E → Prop}
    (h0 : SemistableReductionCriterion vE r fun _ _ => True) (h : ∀ i ∈ s, SemistableReductionCriterion vE r (P i)) : SemistableReductionCriterion vE r fun c c' => ∀ i ∈ s, P i c c' := by
  induction s using Finset.induction_on with
  | empty => exact h0.mono fun _ _ _ i hi => absurd hi (Finset.notMem_empty i)
  | insert a s _ ih =>
    refine ((h a (Finset.mem_insert_self a s)).and (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).mono ?_
    rintro c c' ⟨h1, h2⟩ i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact h1
    · exact h2 i hi

theorem SemistableReductionCriterion.exists {r : ℝ≥0} {P : E → E → Prop} (h : SemistableReductionCriterion vE r P) :
    ∃ c c' : E, r < vE c ∧ 0 < vE c' ∧ vE c' < r ∧ P c c' := by
  obtain ⟨B, b, h1, h2, h3, H⟩ := h
  exact ⟨B, b, h1, h2, h3, H B b h1 le_rfl le_rfl h3⟩

theorem of_true {r : ℝ≥0} (hr : 0 < r) (hϖ : ∃ ϖ : E, ϖ ≠ 0 ∧ vE ϖ < 1) : SemistableReductionCriterion vE r fun _ _ => True := by
  obtain ⟨ϖ, hϖ0, hϖ1⟩ := hϖ
  have hϖp : 0 < vE ϖ := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vE).2 hϖ0)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr hϖ1
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hr) hϖ1
  refine ⟨(ϖ ^ m)⁻¹, ϖ ^ n, ?_, by rw [map_pow]; exact pow_pos hϖp n, by rw [map_pow]; exact hn, fun _ _ _ _ _ _ => trivial⟩
  rw [map_inv₀, map_pow]
  exact (lt_inv_comm₀ (pow_pos hϖp m) hr).1 hm

variable [IsAlgClosed E]

theorem pow_ne_zero {r : ℝ≥0} (hr : 0 < r) (hrv : ∀ e : E, vE e ≠ r) {m : ℕ} (hm : m ≠ 0) (e : E) : vE e ≠ r ^ m := by
  intro he
  by_cases h0 : e = 0
  · rw [h0, map_zero] at he; exact (pow_pos hr m).ne' he.symm
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq e (Nat.pos_of_ne_zero hm)
  apply hrv β
  rw [← hβ, map_pow] at he
  exact (pow_left_inj₀ zero_le zero_le hm).1 he

theorem monomial_of_forall {r : ℝ≥0} (hr : 0 < r) (hrv : ∀ e : E, vE e ≠ r) (hϖ : ∃ ϖ : E, ϖ ≠ 0 ∧ vE ϖ < 1)
    (Φ : E → ℤ → E → E → Prop)
    (hpos : ∀ (e : E) (m : ℕ) (c c' : E), vE e * vE c ^ m ≤ 1 → Φ e m c c')
    (hneg : ∀ (e : E) (m : ℕ) (c c' : E), vE e ≤ vE c' ^ m → Φ e (-m) c c')
    (e : E) (n : ℤ) (h : vE e * r ^ n ≤ 1) : SemistableReductionCriterion vE r (Φ e n) := by
  have h0 := of_true hr hϖ
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · by_cases hm : m = 0
    · subst hm
      refine h0.mono fun c c' _ => hpos e 0 c c' ?_
      simpa using h
    rw [zpow_natCast] at h
    by_cases he : e = 0
    · exact h0.mono fun c c' _ => hpos e m c c' (by rw [he, map_zero, zero_mul]; exact zero_le_one)
    have hlt : vE e * r ^ m < 1 := lt_of_le_of_ne h fun h1 => pow_ne_zero hr hrv hm e⁻¹ (by
      rw [map_inv₀]; exact (eq_inv_of_mul_eq_one_right h1).symm)
    have he0 : 0 < vE e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vE).2 he)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq e⁻¹ (Nat.pos_of_ne_zero hm)
    have hβv : vE β ^ m = (vE e)⁻¹ := by rw [← map_pow, hβ, map_inv₀]
    have hrβ : r < vE β := by
      refine lt_of_pow_lt_pow_left₀ m zero_le ?_
      rw [hβv, ← one_div]; exact (lt_div_iff₀ he0).2 (by rw [mul_comm]; exact hlt)
    obtain ⟨B, b, h1, h2, h3, -⟩ := h0
    exact ⟨β, b, hrβ, h2, h3, fun c c' a1 a2 _ _ => hpos e m c c' (by
      calc vE e * vE c ^ m ≤ vE e * vE β ^ m := mul_le_mul' le_rfl (pow_le_pow_left₀ zero_le a2 m)
        _ = 1 := by rw [hβv, mul_inv_cancel₀ he0.ne'])⟩
  · by_cases hm : m = 0
    · subst hm
      refine h0.mono fun c c' _ => ?_
      have := hneg e 0 c c' (by simpa using h)
      simpa using this
    rw [zpow_neg, zpow_natCast] at h
    have hrm : 0 < r ^ m := pow_pos hr m
    have hle : vE e ≤ r ^ m := by
      have := mul_le_mul_of_nonneg_right h (zero_le : (0 : ℝ≥0) ≤ r ^ m)
      rwa [mul_assoc, inv_mul_cancel₀ hrm.ne', mul_one, one_mul] at this
    by_cases he : e = 0
    · exact h0.mono fun c c' _ => hneg e m c c' (by rw [he, map_zero]; exact zero_le)
    have hlt : vE e < r ^ m := lt_of_le_of_ne hle (pow_ne_zero hr hrv hm e)
    have he0 : 0 < vE e := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vE).2 he)
    obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq e (Nat.pos_of_ne_zero hm)
    have hβv : vE β ^ m = vE e := by rw [← map_pow, hβ]
    have hβr : vE β < r := lt_of_pow_lt_pow_left₀ m zero_le (by rw [hβv]; exact hlt)
    have hβ0 : 0 < vE β := pos_of_ne_zero fun h0 => by rw [h0, zero_pow hm] at hβv; exact he0.ne' hβv.symm
    obtain ⟨B, b, h1, h2, h3, -⟩ := h0
    exact ⟨B, β, h1, hβ0, hβr, fun c c' _ _ a3 _ => hneg e m c c' (by
      rw [← hβv]; exact pow_le_pow_left₀ zero_le a3 m)⟩

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.LineBlowup
