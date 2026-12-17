import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.GroupActionData
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma mem_valuationSubring_iff_norm_le_one {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe]
  simp

lemma isUnit_iff_norm_eq_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨w, rfl⟩
    have h1 := mem_valuationSubring_iff_norm_le_one.1 w.val.2
    have h2 := mem_valuationSubring_iff_norm_le_one.1 w.inv.2
    have h3 : (w.val : F) * (w.inv : F) = 1 := congrArg Subtype.val w.val_inv
    have h4 : ‖(w.val : F)‖ * ‖(w.inv : F)‖ = 1 := by rw [← norm_mul, h3, norm_one]
    nlinarith [norm_nonneg (w.val : F), norm_nonneg (w.inv : F)]
  · intro h
    have ha0 : (a : F) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    let b : (NormedField.valuation (K := F)).valuationSubring :=
      ⟨(a : F)⁻¹, mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])⟩
    have hab : a * b = 1 := Subtype.ext (by
      change (a : F) * (a : F)⁻¹ = 1
      exact mul_inv_cancel₀ ha0)
    exact IsUnit.of_mul_eq_one (a := a) b hab

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one]
  have := mem_valuationSubring_iff_norm_le_one.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne this h
  · intro h
    exact h.ne

noncomputable def restrictScalars (x : F) : residue F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residue_mk {x : F} (h : ‖x‖ ≤ 1) : restrictScalars x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ := by
  rw [restrictScalars, dif_pos h]

lemma residue_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    restrictScalars (a : F) = IsLocalRing.residue _ a := residue_mk (mem_valuationSubring_iff_norm_le_one.1 a.2)

lemma residue_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x + y) = restrictScalars x + restrictScalars y := by
  have hxy : ‖x + y‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
  rw [residue_mk hx, residue_mk hy, residue_mk hxy, ← map_add]
  rfl

lemma residue_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x * y) = restrictScalars x * restrictScalars y := by
  have hxy : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    exact mul_le_one₀ hx (norm_nonneg _) hy
  rw [residue_mk hx, residue_mk hy, residue_mk hxy, ← map_mul]
  rfl

lemma residue_neg {x : F} (hx : ‖x‖ ≤ 1) : restrictScalars (-x) = -restrictScalars x := by
  have hx' : ‖-x‖ ≤ 1 := by rwa [norm_neg]
  rw [residue_mk hx, residue_mk hx', ← map_neg]
  rfl

lemma residue_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars (x - y) = restrictScalars x - restrictScalars y := by
  rw [sub_eq_add_neg, residue_add hx (by rwa [norm_neg]), residue_neg hy, sub_eq_add_neg]

lemma residue_one : restrictScalars (1 : F) = 1 := by
  rw [residue_mk (by simp), ← map_one (IsLocalRing.residue _)]
  rfl

lemma residue_zero : restrictScalars (0 : F) = 0 := by
  rw [residue_mk (by simp), ← map_zero (IsLocalRing.residue _)]
  rfl

lemma residue_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : restrictScalars x = 0 ↔ ‖x‖ < 1 := by
  rw [residue_mk hx, residue_eq_zero_iff_norm_lt_one]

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

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    restrictScalars (∑ i ∈ s, f i) = ∑ i ∈ s, restrictScalars (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_zero]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, residue_add (h a (Finset.mem_insert_self a s))
      (norm_sum_le_one s f hs), ih hs]

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    restrictScalars (∏ i ∈ s, f i) = ∏ i ∈ s, restrictScalars (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [residue_one]
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, residue_mul (h a (Finset.mem_insert_self a s))
      (norm_prod_le_one s f hs), ih hs]

lemma residue_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : restrictScalars (x ^ n) = restrictScalars x ^ n := by
  induction n with
  | zero => simp [residue_one]
  | succ n ih =>
    rw [pow_succ, residue_mul (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx) hx, ih, pow_succ]

lemma residue_congr {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : restrictScalars x = restrictScalars y := by
  have hn : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff hn]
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

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma residue_eq_iff {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : restrictScalars x = restrictScalars y ↔ ‖x - y‖ < 1 := by
  refine ⟨fun h => ?_, residue_congr hx hy⟩
  have hn : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max x (-y)).trans (max_le hx (by rwa [norm_neg]))
  rw [← residue_eq_zero_iff hn, residue_sub hx hy, h, sub_self]

lemma norm_add_lt_one {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

lemma norm_add_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma norm_sub_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact norm_add_le_one hx (by rwa [norm_neg])

lemma norm_mul_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  exact mul_le_one₀ hx (norm_nonneg _) hy

lemma norm_pow_le_one {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) hx

lemma norm_mul_lt_one_of_lt_one_left {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hy) hx

lemma norm_mul_lt_one_of_lt_one_right {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [mul_comm]
  exact norm_mul_lt_one_of_lt_one_left hy hx

lemma residue_eval₂ {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (ε : R →+* residue F)
    (hf : ∀ c, ‖f c‖ ≤ 1) (hε : ∀ c, ε c = restrictScalars (f c)) (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1)
    (Q : MvPolynomial σ R) : restrictScalars (MvPolynomial.eval₂ f w Q) = MvPolynomial.eval₂ ε (fun i => restrictScalars (w i)) Q := by
  classical
  have hp : ∀ d : σ →₀ ℕ, ‖∏ i ∈ d.support, w i ^ d i‖ ≤ 1 := fun d =>
    norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _
  rw [MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    residue_sum _ _ fun d _ => norm_mul_le_one (hf _) (hp d)]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [residue_mul (hf _) (hp d), residue_prod _ _ fun i _ => norm_pow_le_one (hw i) _, hε]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => residue_pow (hw i) _)

lemma norm_eval₂_le {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (hf : ∀ c, ‖f c‖ ≤ 1)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) : ‖MvPolynomial.eval₂ f w Q‖ ≤ 1 := by
  classical
  rw [MvPolynomial.eval₂_eq]
  exact norm_sum_le_one _ _ fun d _ => norm_mul_le_one (hf _)
    (norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _)

lemma norm_eval₂_lt {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) (hQ : ∀ d, ‖f (Q.coeff d)‖ < 1) :
    ‖MvPolynomial.eval₂ f w Q‖ < 1 := by
  classical
  rw [MvPolynomial.eval₂_eq]
  exact norm_sum_lt_one _ _ fun d _ => norm_mul_lt_one_of_lt_one_left (hQ d)
    (norm_prod_le_one _ _ fun i _ => norm_pow_le_one (hw i) _)

end

end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.GoodReductionLifting
