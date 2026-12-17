import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma mem_valuationSubring_iff {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_valuationSubring_iff (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff.1 w.val.2
    have h2 := mem_valuationSubring_iff.1 w.inv.2
    have h3 : (w.val : F) * (w.inv : F) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : F)‖ * ‖(w.inv : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : F), norm_nonneg (w.inv : F)]
  · intro h
    have ha0 : (a : F) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
    let b : (NormedField.valuation (K := F)).valuationSubring :=
      ⟨(a : F)⁻¹, mem_valuationSubring_iff.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

lemma isLocalRing_residue_eq_zero_iff (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_valuationSubring_iff]
  have := mem_valuationSubring_iff.1 a.2
  constructor
  · intro h; exact lt_of_le_of_ne this h
  · intro h; exact h.ne

noncomputable def residue (x : F) : Desingularization.NonarchimedeanAnalysis.NormResidueField F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ else 0

lemma residue_eq_isLocalRing_residue {x : F} (h : ‖x‖ ≤ 1) : residue x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ := by
  rw [residue, dif_pos h]

lemma residue_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    residue (a : F) = IsLocalRing.residue _ a := residue_eq_isLocalRing_residue (mem_valuationSubring_iff.1 a.2)

lemma residue_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue hy, residue_eq_isLocalRing_residue hxy, ← map_add]; rfl

lemma residue_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have hxy : ‖x * y‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue hy, residue_eq_isLocalRing_residue hxy, ← map_mul]; rfl

lemma residue_neg {x : F} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  have hx' : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  rw [residue_eq_isLocalRing_residue hx, residue_eq_isLocalRing_residue hx', ← map_neg]; rfl

lemma residue_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, sub_eq_add_neg]

lemma residue_one : residue (1 : F) = 1 := by rw [residue_eq_isLocalRing_residue (by simp), ← map_one (IsLocalRing.residue _)]; rfl

lemma residue_zero : residue (0 : F) = 0 := by rw [residue_eq_isLocalRing_residue (by simp), ← map_zero (IsLocalRing.residue _)]; rfl

lemma residue_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_eq_isLocalRing_residue hx, isLocalRing_residue_eq_zero_iff]

lemma exists_residue_eq (y : Desingularization.NonarchimedeanAnalysis.NormResidueField F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residue x = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, mem_valuationSubring_iff.1 a.2, residue_coe a⟩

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
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun i _ => norm_nonneg _) h

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (h a (Finset.mem_insert_self a s))
      (norm_sum_le_one s f hs), ih hs]

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul (h a (Finset.mem_insert_self a s))
      (norm_prod_le_one s f hs), ih hs]

lemma residue_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_congr {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residue x = residue y := by
  have hn : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff hn]
  exact h

lemma residue_inv {x : F} (hx : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at hx; exact zero_ne_one hx
  have h1 : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have h2 : residue x * residue x⁻¹ = 1 := by rw [← residue_mul hx.le h1, mul_inv_cancel₀ hx0, residue_one]
  exact (eq_inv_of_mul_eq_one_right h2)

end

end Desingularization.SemistableReduction.AnalyticFrames.JacobianBaseMatrix
