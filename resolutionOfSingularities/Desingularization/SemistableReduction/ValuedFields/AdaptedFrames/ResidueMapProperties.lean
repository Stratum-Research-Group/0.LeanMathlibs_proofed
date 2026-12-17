import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma mem_valuationSubring {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_valuationSubring (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring.1 w.val.2
    have h2 := mem_valuationSubring.1 w.inv.2
    have h3 : (w.val : F) * (w.inv : F) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : F)‖ * ‖(w.inv : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : F), norm_nonneg (w.inv : F)]
  · intro h
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    let b : (NormedField.valuation (K := F)).valuationSubring :=
      ⟨(a : F)⁻¹, mem_valuationSubring.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring]
  have := mem_valuationSubring.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne this h
  · intro h
    exact h.ne

noncomputable def restrictScalars (x : F) : residue F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring.2 h⟩ else 0

lemma residue_of {x : F} (h : ‖x‖ ≤ 1) : restrictScalars x = IsLocalRing.residue _ ⟨x, mem_valuationSubring.2 h⟩ := by
  rw [restrictScalars, dif_pos h]

lemma residue_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    restrictScalars (a : F) = IsLocalRing.residue _ a := residue_of (mem_valuationSubring.1 a.2)

lemma residue_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x + y) = restrictScalars x + restrictScalars y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [residue_of hx, residue_of hy, residue_of hxy, ← map_add]
  rfl

lemma residue_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x * y) = restrictScalars x * restrictScalars y := by
  have hxy : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [residue_of hx, residue_of hy, residue_of hxy, ← map_mul]
  rfl

lemma residue_neg {x : F} (hx : ‖x‖ ≤ 1) : restrictScalars (-x) = -restrictScalars x := by
  have hx' : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  rw [residue_of hx, residue_of hx', ← map_neg]
  rfl

lemma map_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x - y) = restrictScalars x - restrictScalars y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, sub_eq_add_neg]

lemma residue_one : restrictScalars (1 : F) = 1 := by
  rw [residue_of (by simp), ← map_one (IsLocalRing.residue _)]
  rfl

lemma map_zero : restrictScalars (0 : F) = 0 := by
  rw [residue_of (by simp), ← _root_.map_zero (IsLocalRing.residue _)]
  rfl

lemma residue_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : restrictScalars x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_of hx, residue_eq_zero_iff_norm_lt_one]

lemma map_surjective (y : residue F) : ∃ x : F, ‖x‖ ≤ 1 ∧ restrictScalars x = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, mem_valuationSubring.1 a.2, residue_coe a⟩

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) h

lemma map_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    restrictScalars (∑ i ∈ s, f i) = ∑ i ∈ s, restrictScalars (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [map_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (h a (Finset.mem_insert_self a s))
      (norm_sum_le_one s f hs), ih hs]

lemma map_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    restrictScalars (∏ i ∈ s, f i) = ∏ i ∈ s, restrictScalars (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul (h a (Finset.mem_insert_self a s))
      (norm_prod_le_one s f hs), ih hs]

lemma map_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : restrictScalars (x ^ n) = restrictScalars x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_congr {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : restrictScalars x = restrictScalars y := by
  have hn : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  rw [← sub_eq_zero, ← map_sub hx hy, residue_eq_zero_iff hn]
  exact h

lemma residue_inv {x : F} (hx : ‖x‖ = 1) : restrictScalars x⁻¹ = (restrictScalars x)⁻¹ := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have h1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have h2 : restrictScalars x * restrictScalars x⁻¹ = 1 := by rw [← residue_mul hx.le h1, mul_inv_cancel₀ hx0, residue_one]
  exact eq_inv_of_mul_eq_one_right h2

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.ValuedDerivation
