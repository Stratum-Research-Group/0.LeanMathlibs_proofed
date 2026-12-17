import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationRingExtensions.StandardShapeExtension
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

abbrev residueField := IsLocalRing.ResidueField (w.valuationSubring)

noncomputable def residueMap (z : Ω) : residueField w :=
  if h : w z ≤ 1 then IsLocalRing.residue _ ⟨z, h⟩ else 0

variable {w}

theorem residue_algebraMap (z : Ω) (h : w z ≤ 1) : residueMap w z = IsLocalRing.residue _ ⟨z, h⟩ := dif_pos h

theorem le_mul {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : w (a * b) ≤ 1 := by
  rw [map_mul]
  exact mul_le_one' ha hb

theorem residue_add {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : residueMap w (a + b) = residueMap w a + residueMap w b := by
  rw [residue_algebraMap _ (w.map_add_le ha hb), residue_algebraMap a ha, residue_algebraMap b hb, ← map_add]
  rfl

theorem residue_mul {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : residueMap w (a * b) = residueMap w a * residueMap w b := by
  rw [residue_algebraMap _ (le_mul ha hb), residue_algebraMap a ha, residue_algebraMap b hb, ← map_mul]
  rfl

theorem residue_neg {a : Ω} (ha : w a ≤ 1) : residueMap w (-a) = -residueMap w a := by
  rw [residue_algebraMap _ (by rwa [w.map_neg]), residue_algebraMap a ha, ← map_neg]
  rfl

theorem residue_sub {a b : Ω} (ha : w a ≤ 1) (hb : w b ≤ 1) : residueMap w (a - b) = residueMap w a - residueMap w b := by
  rw [sub_eq_add_neg, residue_add ha (by rwa [w.map_neg]), residue_neg hb, ← sub_eq_add_neg]

theorem residue_one : residueMap w (1 : Ω) = 1 := by
  rw [residue_algebraMap _ (by simp), ← map_one (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem residue_zero : residueMap w (0 : Ω) = 0 := by
  rw [residue_algebraMap _ (by simp), ← map_zero (IsLocalRing.residue w.valuationSubring)]
  rfl

theorem le_pow {a : Ω} (ha : w a ≤ 1) (n : ℕ) : w (a ^ n) ≤ 1 := by
  rw [map_pow]
  exact pow_le_one₀ zero_le ha

theorem residue_pow {a : Ω} (ha : w a ≤ 1) (n : ℕ) : residueMap w (a ^ n) = residueMap w a ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih => rw [pow_succ, residue_mul (le_pow ha n) ha, ih, pow_succ]

theorem le_sum {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∑ i ∈ s, f i) ≤ 1 := w.map_sum_le h

theorem residue_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    residueMap w (∑ i ∈ s, f i) = ∑ i ∈ s, residueMap w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      residue_add (h a (Finset.mem_insert_self a s))
        (le_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem le_prod {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    w (∏ i ∈ s, f i) ≤ 1 := by
  rw [map_prod]
  exact Finset.prod_le_one₀ (fun _ _ => zero_le) h

theorem residue_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, w (f i) ≤ 1) :
    residueMap w (∏ i ∈ s, f i) = ∏ i ∈ s, residueMap w (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      residue_mul (h a (Finset.mem_insert_self a s))
        (le_prod s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

theorem residue_eq_zero_iff {z : Ω} (h : w z ≤ 1) : residueMap w z = 0 ↔ w z < 1 := by
  rw [residue_algebraMap z h, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_iff_val_lt_one.1 (Valuation.isEquiv_valuation_valuationSubring w)).symm

theorem valuation_eq_one_of_residue_ne_zero {z : Ω} (h : w z ≤ 1) (hz : residueMap w z ≠ 0) : w z = 1 :=
  le_antisymm h (not_lt.1 fun hl => hz ((residue_eq_zero_iff h).2 hl))

theorem residue_inv {z : Ω} (h : w z = 1) : residueMap w z⁻¹ = (residueMap w z)⁻¹ := by
  have hz : z ≠ 0 := fun h0 => by simp [h0] at h
  have hi : w z⁻¹ = 1 := by rw [map_inv₀, h, inv_one]
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← residue_mul h.le hi.le, mul_inv_cancel₀ hz, residue_one]

noncomputable def specialFiberResidueField (C : Subfield Ω) : Subfield (residueField w) where
  carrier := {y | ∃ c : Ω, c ∈ C ∧ w c ≤ 1 ∧ residueMap w c = y}
  zero_mem' := ⟨0, C.zero_mem, by simp, residue_zero⟩
  one_mem' := ⟨1, C.one_mem, by simp, residue_one⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, ha1, rfl⟩ ⟨b, hb, hb1, rfl⟩
    exact ⟨a + b, C.add_mem ha hb, w.map_add_le ha1 hb1, residue_add ha1 hb1⟩
  mul_mem' := by
    rintro _ _ ⟨a, ha, ha1, rfl⟩ ⟨b, hb, hb1, rfl⟩
    exact ⟨a * b, C.mul_mem ha hb, le_mul ha1 hb1, residue_mul ha1 hb1⟩
  neg_mem' := by
    rintro _ ⟨a, ha, ha1, rfl⟩
    exact ⟨-a, C.neg_mem ha, by rwa [w.map_neg], residue_neg ha1⟩
  inv_mem' := by
    rintro _ ⟨a, ha, ha1, rfl⟩
    by_cases h0 : residueMap w a = 0
    · exact ⟨0, C.zero_mem, by simp, by rw [h0, inv_zero, residue_zero]⟩
    · have h1 := valuation_eq_one_of_residue_ne_zero ha1 h0
      exact ⟨a⁻¹, C.inv_mem ha, by rw [map_inv₀, h1, inv_one], residue_inv h1⟩

theorem residue_mem_residueSubfield {C : Subfield Ω} {c : Ω} (hc : c ∈ C) (h : w c ≤ 1) : residueMap w c ∈ specialFiberResidueField C :=
  ⟨c, hc, h, rfl⟩

end

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.TameExtensionCompatibility.ResidueReduction
