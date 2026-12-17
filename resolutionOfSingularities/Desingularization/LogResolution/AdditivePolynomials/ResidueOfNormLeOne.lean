import Desingularization.LogResolution.AdditivePolynomials.InfiniteDeckTowerCurve
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

private lemma nlo_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

private lemma nlo_neg {x : F} (hx : ‖x‖ ≤ 1) : ‖-x‖ ≤ 1 := by
  rwa [norm_neg]

private lemma nlo_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact nlo_add hx (nlo_neg hy)

private lemma nlo_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma nlo_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact nlo_mul ih hx

lemma mem_valuationSubring_iff_norm_le_one {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

lemma isUnit_iff_norm_eq_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  have ha : ‖(a : F)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2
  constructor
  · intro h
    obtain ⟨b, hb⟩ := h.exists_right_inv
    have hb' : (a : F) * (b : F) = 1 := congrArg Subtype.val hb
    have hbn : ‖(b : F)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 b.2
    have hn : ‖(a : F)‖ * ‖(b : F)‖ = 1 := by rw [← norm_mul, hb', norm_one]
    refine le_antisymm ha ?_
    nlinarith [norm_nonneg (a : F), norm_nonneg (b : F)]
  · intro h
    have hne : (a : F) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hmem : (a : F)⁻¹ ∈ (NormedField.valuation (K := F)).valuationSubring :=
      mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : F)⁻¹, hmem⟩, Subtype.ext (mul_inv_cancel₀ hne)⟩

lemma residue_eq_zero_iff_norm_lt_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  have ha : ‖(a : F)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 a.2
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    isUnit_iff_norm_eq_one]
  constructor
  · intro h
    exact lt_of_le_of_ne ha h
  · intro h h'
    exact (ne_of_lt h) h'

noncomputable def residueOfNormLeOne (x : F) : Desingularization.NonarchimedeanAnalysis.NormResidueField F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residueOfNormLeOne_eq_residue {x : F} (h : ‖x‖ ≤ 1) : residueOfNormLeOne x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff_norm_le_one.2 h⟩ := by
  rw [residueOfNormLeOne, dif_pos h]

lemma residueOfNormLeOne_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    residueOfNormLeOne (a : F) = IsLocalRing.residue _ a := by
  exact residueOfNormLeOne_eq_residue (mem_valuationSubring_iff_norm_le_one.1 a.2)

lemma residueOfNormLeOne_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOfNormLeOne (x + y) = residueOfNormLeOne x + residueOfNormLeOne y := by
  rw [residueOfNormLeOne_eq_residue hx, residueOfNormLeOne_eq_residue hy,
    residueOfNormLeOne_eq_residue (nlo_add hx hy), ← map_add]
  all_goals rfl

lemma residueOfNormLeOne_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOfNormLeOne (x * y) = residueOfNormLeOne x * residueOfNormLeOne y := by
  rw [residueOfNormLeOne_eq_residue hx, residueOfNormLeOne_eq_residue hy,
    residueOfNormLeOne_eq_residue (nlo_mul hx hy), ← map_mul]
  all_goals rfl

lemma residueOfNormLeOne_neg {x : F} (hx : ‖x‖ ≤ 1) : residueOfNormLeOne (-x) = -residueOfNormLeOne x := by
  rw [residueOfNormLeOne_eq_residue hx, residueOfNormLeOne_eq_residue (nlo_neg hx), ← map_neg]
  all_goals rfl

lemma residueOfNormLeOne_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOfNormLeOne (x - y) = residueOfNormLeOne x - residueOfNormLeOne y := by
  rw [residueOfNormLeOne_eq_residue hx, residueOfNormLeOne_eq_residue hy,
    residueOfNormLeOne_eq_residue (nlo_sub hx hy), ← map_sub]
  all_goals rfl

lemma residueOfNormLeOne_one : residueOfNormLeOne (1 : F) = 1 := by
  rw [residueOfNormLeOne_eq_residue norm_one.le]
  exact map_one (IsLocalRing.residue _)

lemma residueOfNormLeOne_zero : residueOfNormLeOne (0 : F) = 0 := by
  rw [residueOfNormLeOne_eq_residue (by rw [norm_zero]; exact zero_le_one)]
  exact map_zero (IsLocalRing.residue _)

lemma residueOfNormLeOne_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : residueOfNormLeOne x = 0 ↔ ‖x‖ < 1 := by
  rw [residueOfNormLeOne_eq_residue hx]
  exact residue_eq_zero_iff_norm_lt_one _

lemma exists_residueOfNormLeOne_eq (y : Desingularization.NonarchimedeanAnalysis.NormResidueField F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residueOfNormLeOne x = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, mem_valuationSubring_iff_norm_le_one.1 a.2, residueOfNormLeOne_coe a⟩

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i t hi ih h
    rw [Finset.sum_insert hi]
    exact nlo_add (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i t hi ih h
    rw [Finset.prod_insert hi]
    exact nlo_mul (h i (Finset.mem_insert_self i t))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro i t hi ih h
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h i (Finset.mem_insert_self i t)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

lemma residueOfNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueOfNormLeOne (∑ i ∈ s, f i) = ∑ i ∈ s, residueOfNormLeOne (f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty]
    exact residueOfNormLeOne_zero
  · intro i t hi ih h
    have ht : ∀ j ∈ t, ‖f j‖ ≤ 1 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      residueOfNormLeOne_add (h i (Finset.mem_insert_self i t)) (norm_sum_le_one t f ht), ih ht]

lemma residueOfNormLeOne_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residueOfNormLeOne (∏ i ∈ s, f i) = ∏ i ∈ s, residueOfNormLeOne (f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.prod_empty]
    exact residueOfNormLeOne_one
  · intro i t hi ih h
    have ht : ∀ j ∈ t, ‖f j‖ ≤ 1 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.prod_insert hi,
      residueOfNormLeOne_mul (h i (Finset.mem_insert_self i t)) (norm_prod_le_one t f ht), ih ht]

lemma residueOfNormLeOne_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : residueOfNormLeOne (x ^ n) = residueOfNormLeOne x ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero]
    exact residueOfNormLeOne_one
  | succ n ih =>
    rw [pow_succ, pow_succ, residueOfNormLeOne_mul (nlo_pow hx n) hx, ih]

lemma residueOfNormLeOne_eq_of_norm_sub_lt_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residueOfNormLeOne x = residueOfNormLeOne y := by
  have h0 := (residueOfNormLeOne_eq_zero_iff (nlo_sub hx hy)).2 h
  rw [residueOfNormLeOne_sub hx hy, sub_eq_zero] at h0
  exact h0

lemma residueOfNormLeOne_inv {x : F} (hx : ‖x‖ = 1) : residueOfNormLeOne x⁻¹ = (residueOfNormLeOne x)⁻¹ := by
  have hne : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hxi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have hmul := residueOfNormLeOne_mul hx.le hxi
  rw [mul_inv_cancel₀ hne, residueOfNormLeOne_one] at hmul
  exact eq_inv_of_mul_eq_one_right hmul.symm

end
section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma residueOfNormLeOne_eq_iff {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residueOfNormLeOne x = residueOfNormLeOne y ↔ ‖x - y‖ < 1 := by
  constructor
  · intro h
    have h0 : residueOfNormLeOne (x - y) = 0 := by
      rw [residueOfNormLeOne_sub hx hy, h, sub_self]
    exact (residueOfNormLeOne_eq_zero_iff (nlo_sub hx hy)).1 h0
  · exact residueOfNormLeOne_eq_of_norm_sub_lt_one hx hy

lemma norm_add_lt_one {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 := by
  exact (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)

lemma norm_add_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 := by
  exact nlo_add hx hy

lemma norm_sub_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  exact nlo_sub hx hy

lemma norm_mul_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  exact nlo_mul hx hy

lemma norm_pow_le_one {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  exact nlo_pow hx n

lemma norm_mul_lt_one_of_lt_of_le {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

lemma norm_mul_lt_one_of_le_of_lt {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma nlo_eval₂ {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (hf : ∀ c, ‖f c‖ ≤ 1)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) : ‖MvPolynomial.eval₂ f w Q‖ ≤ 1 := by
  induction Q using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.eval₂_C]
    exact hf a
  next p q hp hq =>
    rw [MvPolynomial.eval₂_add]
    exact nlo_add hp hq
  next p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    exact nlo_mul hp (hw i)

lemma residueOfNormLeOne_eval₂ {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (ε : R →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F)
    (hf : ∀ c, ‖f c‖ ≤ 1) (hε : ∀ c, ε c = residueOfNormLeOne (f c)) (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1)
    (Q : MvPolynomial σ R) : residueOfNormLeOne (MvPolynomial.eval₂ f w Q) = MvPolynomial.eval₂ ε (fun i => residueOfNormLeOne (w i)) Q := by
  induction Q using MvPolynomial.induction_on
  next a =>
    rw [MvPolynomial.eval₂_C, MvPolynomial.eval₂_C]
    exact (hε a).symm
  next p q hp hq =>
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_add,
      residueOfNormLeOne_add (nlo_eval₂ f hf w hw p) (nlo_eval₂ f hf w hw q), hp, hq]
  next p i hp =>
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, MvPolynomial.eval₂_X,
      residueOfNormLeOne_mul (nlo_eval₂ f hf w hw p) (hw i), hp]

lemma norm_eval₂_le_one {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (hf : ∀ c, ‖f c‖ ≤ 1)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) : ‖MvPolynomial.eval₂ f w Q‖ ≤ 1 := by
  exact nlo_eval₂ f hf w hw Q

lemma norm_eval₂_lt_one {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) (hQ : ∀ d, ‖f (Q.coeff d)‖ < 1) :
    ‖MvPolynomial.eval₂ f w Q‖ < 1 := by
  rw [MvPolynomial.eval₂_eq]
  refine norm_sum_lt_one _ _ fun d _ => ?_
  exact norm_mul_lt_one_of_lt_of_le (hQ d) (norm_prod_le_one _ _ fun i _ => nlo_pow (hw i) _)

end
end Desingularization.LogResolution.AnalyticFrames.ResidueEvaluation
