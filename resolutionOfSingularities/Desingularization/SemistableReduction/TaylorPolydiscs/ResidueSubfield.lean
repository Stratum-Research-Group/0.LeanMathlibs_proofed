import Desingularization.SemistableReduction.TaylorPolydiscs.MaximalGraphResidues
open Polynomial

namespace Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs

open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type*} [NormedField P] [IsUltrametricDist P]

lemma mem_valuationSubring_iff_norm_le_one {x : P} : x ∈ (NormedField.valuation (K := P)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, ← NNReal.coe_le_coe]
  rfl

lemma isUnit_valuationSubring_iff_norm_eq_one (a : (NormedField.valuation (K := P)).valuationSubring) :
    IsUnit a ↔ ‖(a : P)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff_norm_le_one.1 w.val.2
    have h2 := mem_valuationSubring_iff_norm_le_one.1 w.inv.2
    have h3 : (w.val : P) * (w.inv : P) = 1 := by
      have := congrArg Subtype.val w.val_inv
      rwa [MulMemClass.coe_mul, OneMemClass.coe_one] at this
    have h4 := congrArg norm h3
    rw [norm_mul, norm_one] at h4
    refine le_antisymm h1 ?_
    by_contra h
    rw [not_le] at h
    have := mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h h2
    linarith
  · intro h
    have h0 : (a : P) ≠ 0 := by rw [← norm_ne_zero_iff, h]; exact one_ne_zero
    have hi : (a : P)⁻¹ ∈ (NormedField.valuation (K := P)).valuationSubring :=
      mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext (by simp [h0])⟩

lemma isLocalRing_residue_eq_zero_iff (a : (NormedField.valuation (K := P)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : P)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff_norm_eq_one]
  have := mem_valuationSubring_iff_norm_le_one.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h h'; linarith

noncomputable def residue (x : P) : Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residue_eq_isLocalRing_residue {x : P} (h : ‖x‖ ≤ 1) : residue x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ := by
  simp [residue, h]

lemma norm_add_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)

lemma norm_mul_le_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

lemma residue_add {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue hy, residue_eq_isLocalRing_residue (norm_add_le_one hx hy), ← map_add]; rfl

lemma residue_mul {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue hy, residue_eq_isLocalRing_residue (norm_mul_le_one hx hy), ← map_mul]; rfl

lemma residue_neg {x : P} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue (by rwa [norm_neg]), ← map_neg]; rfl

lemma residue_one : residue (1 : P) = 1 := by
  rw [residue_eq_isLocalRing_residue (by simp), ← map_one (IsLocalRing.residue _)]; rfl

lemma residue_zero : residue (0 : P) = 0 := by
  rw [residue_eq_isLocalRing_residue (by simp), ← map_zero (IsLocalRing.residue _)]; rfl

lemma residue_pow {x : P} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih,
      pow_succ]

lemma residue_eq_zero_iff_norm_lt_one {x : P} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_isLocalRing_residue hx, isLocalRing_residue_eq_zero_iff]

lemma residue_eq_residue_iff_norm_sub_lt_one {x y : P} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  have hny : ‖-y‖ ≤ 1 := by rwa [norm_neg]
  rw [← sub_eq_zero, sub_eq_add_neg, ← residue_neg hy, ← residue_add hx hny, ← sub_eq_add_neg,
    residue_eq_zero_iff_norm_lt_one (by rw [sub_eq_add_neg]; exact norm_add_le_one hx hny)]

lemma exists_norm_le_one_residue_eq (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P) : ∃ x : P, ‖x‖ ≤ 1 ∧ residue x = r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  exact ⟨a, mem_valuationSubring_iff_norm_le_one.1 a.2, by rw [residue_eq_isLocalRing_residue (mem_valuationSubring_iff_norm_le_one.1 a.2)]⟩

lemma norm_eq_one_of_residue_ne_zero {x : P} (hx : ‖x‖ ≤ 1) (h : residue x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm hx (not_lt.1 fun h' => h ((residue_eq_zero_iff_norm_lt_one hx).2 h'))

lemma residue_inv {x : P} (hx : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have h0 : x ≠ 0 := by rw [← norm_ne_zero_iff, hx]; exact one_ne_zero
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have : residue x * residue x⁻¹ = 1 := by rw [← residue_mul hx.le hi, mul_inv_cancel₀ h0, residue_one]
  exact (eq_inv_of_mul_eq_one_right this)

noncomputable def residueSubfield {K : Type*} [Field K] (φ : K →+* P) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField P) where
  carrier := {r | ∃ c : K, ‖φ c‖ ≤ 1 ∧ residue (φ c) = r}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a * b, by rw [map_mul]; exact norm_mul_le_one ha hb, by rw [map_mul, residue_mul ha hb]⟩
  one_mem' := ⟨1, by simp, by rw [map_one, residue_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, by rw [map_add]; exact norm_add_le_one ha hb, by rw [map_add, residue_add ha hb]⟩
  zero_mem' := ⟨0, by simp, by rw [map_zero, residue_zero]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨-a, by rwa [map_neg, norm_neg], by rw [map_neg, residue_neg ha]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    by_cases h : residue (φ a) = 0
    · exact ⟨0, by simp, by rw [h, inv_zero, map_zero, residue_zero]⟩
    · have h1 := norm_eq_one_of_residue_ne_zero ha h
      exact ⟨a⁻¹, by rw [map_inv₀, norm_inv, h1, inv_one], by rw [map_inv₀, residue_inv h1]⟩

lemma mem_residueSubfield_iff {K : Type*} [Field K] (φ : K →+* P) (r : Desingularization.NonarchimedeanAnalysis.NormResidueField P) :
    r ∈ residueSubfield φ ↔ ∃ c : K, ‖φ c‖ ≤ 1 ∧ residue (φ c) = r := Iff.rfl

end Desingularization.SemistableReduction.UniversalPolydiscs.MaximalIsometricGraphs
