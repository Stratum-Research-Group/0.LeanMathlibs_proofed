import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma aux_add_le_max (x y : F) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have h := IsUltrametricDist.dist_triangle_max x 0 (-y)
  rwa [dist_zero_right, dist_zero_left, norm_neg, dist_eq_norm, sub_neg_eq_add] at h

lemma aux_add_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  (aux_add_le_max x y).trans (max_le hx hy)

lemma aux_add_lt {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (aux_add_le_max x y).trans_lt (max_lt hx hy)

lemma aux_sub_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact aux_add_le hx (by rwa [norm_neg])

lemma aux_mul_le {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
  rw [norm_mul]
  nlinarith [norm_nonneg x, norm_nonneg y]

lemma aux_pow_le {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact aux_mul_le ih hx

lemma aux_sum_le {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  Finset.sum_induction f (fun z => ‖z‖ ≤ 1) (fun _ _ ha hb => aux_add_le ha hb) (by simp) h

lemma aux_prod_le {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 :=
  Finset.prod_induction f (fun z => ‖z‖ ≤ 1) (fun _ _ ha hb => aux_mul_le ha hb) (by simp) h

lemma aux_sum_lt {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 :=
  Finset.sum_induction f (fun z => ‖z‖ < 1) (fun _ _ ha hb => aux_add_lt ha hb) (by simp) h

lemma aux_eval₂_le {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (hf : ∀ c, ‖f c‖ ≤ 1)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) : ‖MvPolynomial.eval₂ f w Q‖ ≤ 1 := by
  rw [MvPolynomial.eval₂_eq]
  exact aux_sum_le _ _ fun d _ =>
    aux_mul_le (hf _) (aux_prod_le _ _ fun i _ => aux_pow_le (hw i) _)

lemma mem_valuationSubring_iff {x : F} : x ∈ (NormedField.valuation (K := F)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff]
  show ‖x‖₊ ≤ 1 ↔ _
  rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]

lemma isUnit_iff_norm_eq_one (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsUnit a ↔ ‖(a : F)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖u.val.val‖ ≤ 1 := ReductionLiftModIdeal.mem_valuationSubring_iff.1 u.val.2
    have h2 : ‖u.inv.val‖ ≤ 1 := ReductionLiftModIdeal.mem_valuationSubring_iff.1 u.inv.2
    have h3 : u.val.val * u.inv.val = 1 := congrArg Subtype.val u.val_inv
    have h4 : ‖u.val.val‖ * ‖u.inv.val‖ = 1 := by rw [← norm_mul, h3, norm_one]
    apply le_antisymm h1
    nlinarith [norm_nonneg u.val.val, norm_nonneg u.inv.val]
  · intro h
    have h0 : (a : F) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at h
      exact zero_ne_one h
    have hb : ‖(a : F)⁻¹‖ ≤ 1 := by rw [norm_inv, h, inv_one]
    let b : (NormedField.valuation (K := F)).valuationSubring := ⟨(a : F)⁻¹, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hb⟩
    have hab : a * b = 1 := Subtype.ext (mul_inv_cancel₀ h0)
    exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, rfl⟩

lemma residue_valuationSubring_eq_zero_iff (a : (NormedField.valuation (K := F)).valuationSubring) :
    IsLocalRing.residue _ a = 0 ↔ ‖(a : F)‖ < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    ReductionLiftModIdeal.isUnit_iff_norm_eq_one]
  have ha : ‖(a : F)‖ ≤ 1 := ReductionLiftModIdeal.mem_valuationSubring_iff.1 a.2
  constructor
  · intro h
    exact lt_of_le_of_ne ha h
  · intro h h'
    rw [h'] at h
    exact lt_irrefl _ h

noncomputable def residue (x : F) : Desingularization.NonarchimedeanAnalysis.NormResidueField F :=
  if h : ‖x‖ ≤ 1 then IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ else 0

lemma residue_eq_residue_mk {x : F} (h : ‖x‖ ≤ 1) : residue x = IsLocalRing.residue _ ⟨x, mem_valuationSubring_iff.2 h⟩ := by
  rw [ReductionLiftModIdeal.residue, dif_pos h]

lemma residue_coe (a : (NormedField.valuation (K := F)).valuationSubring) :
    residue (a : F) = IsLocalRing.residue _ a := by
  exact ReductionLiftModIdeal.residue_eq_residue_mk (ReductionLiftModIdeal.mem_valuationSubring_iff.1 a.2)

lemma residue_add {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x + y) = residue x + residue y := by
  have e := ReductionLiftModIdeal.residue_coe ((⟨x, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hx⟩ : (NormedField.valuation (K := F)).valuationSubring) + ⟨y, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hy⟩)
  rw [map_add, ← ReductionLiftModIdeal.residue_coe, ← ReductionLiftModIdeal.residue_coe] at e
  exact e

lemma residue_mul {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x * y) = residue x * residue y := by
  have e := ReductionLiftModIdeal.residue_coe ((⟨x, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hx⟩ : (NormedField.valuation (K := F)).valuationSubring) * ⟨y, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hy⟩)
  rw [map_mul, ← ReductionLiftModIdeal.residue_coe, ← ReductionLiftModIdeal.residue_coe] at e
  exact e

lemma residue_neg {x : F} (hx : ‖x‖ ≤ 1) : residue (-x) = -residue x := by
  have e := ReductionLiftModIdeal.residue_coe (-(⟨x, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hx⟩ : (NormedField.valuation (K := F)).valuationSubring))
  rw [map_neg, ← ReductionLiftModIdeal.residue_coe] at e
  exact e

lemma residue_sub {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue (x - y) = residue x - residue y := by
  rw [sub_eq_add_neg, ReductionLiftModIdeal.residue_add hx (by rwa [norm_neg]), ReductionLiftModIdeal.residue_neg hy, ← sub_eq_add_neg]

lemma residue_one : residue (1 : F) = 1 := by
  have e := ReductionLiftModIdeal.residue_coe (1 : (NormedField.valuation (K := F)).valuationSubring)
  rw [map_one] at e
  exact e

lemma residue_zero : residue (0 : F) = 0 := by
  have e := ReductionLiftModIdeal.residue_coe (0 : (NormedField.valuation (K := F)).valuationSubring)
  rw [map_zero] at e
  exact e

lemma residue_eq_zero_iff {x : F} (hx : ‖x‖ ≤ 1) : residue x = 0 ↔ ‖x‖ < 1 := by
  rw [ReductionLiftModIdeal.residue_eq_residue_mk hx]
  exact ReductionLiftModIdeal.residue_valuationSubring_eq_zero_iff ⟨x, ReductionLiftModIdeal.mem_valuationSubring_iff.2 hx⟩

lemma exists_norm_le_one_residue_eq (y : Desingularization.NonarchimedeanAnalysis.NormResidueField F) : ∃ x : F, ‖x‖ ≤ 1 ∧ residue x = y := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective y
  exact ⟨a, ReductionLiftModIdeal.mem_valuationSubring_iff.1 a.2, ReductionLiftModIdeal.residue_coe a⟩

lemma norm_sum_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 :=
  aux_sum_le s f h

lemma norm_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    ‖∏ i ∈ s, f i‖ ≤ 1 :=
  aux_prod_le s f h

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 :=
  aux_sum_lt s f h

lemma residue_sum {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∑ i ∈ s, f i) = ∑ i ∈ s, residue (f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.sum_empty, Finset.sum_empty, ReductionLiftModIdeal.residue_zero]
  · intro a t ha ih h
    have ht : ∀ i ∈ t, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ReductionLiftModIdeal.residue_add (h a (Finset.mem_insert_self a t)) (aux_sum_le t f ht), ih ht]

lemma residue_prod {ι : Type*} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, ‖f i‖ ≤ 1) :
    residue (∏ i ∈ s, f i) = ∏ i ∈ s, residue (f i) := by
  classical
  revert h
  refine Finset.induction_on s ?_ ?_
  · intro _
    rw [Finset.prod_empty, Finset.prod_empty, ReductionLiftModIdeal.residue_one]
  · intro a t ha ih h
    have ht : ∀ i ∈ t, ‖f i‖ ≤ 1 := fun i hi => h i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      ReductionLiftModIdeal.residue_mul (h a (Finset.mem_insert_self a t)) (aux_prod_le t f ht), ih ht]

lemma residue_pow {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : residue (x ^ n) = residue x ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, ReductionLiftModIdeal.residue_one]
  | succ n ih => rw [pow_succ, pow_succ, ReductionLiftModIdeal.residue_mul (aux_pow_le hx n) hx, ih]

lemma residue_eq_of_norm_sub_lt_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (h : ‖x - y‖ < 1) : residue x = residue y := by
  have e := (ReductionLiftModIdeal.residue_eq_zero_iff (aux_sub_le hx hy)).2 h
  rw [ReductionLiftModIdeal.residue_sub hx hy] at e
  exact sub_eq_zero.1 e

lemma residue_inv {x : F} (hx : ‖x‖ = 1) : residue x⁻¹ = (residue x)⁻¹ := by
  have h0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    exact zero_ne_one hx
  have hi : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv, hx, inv_one]
  have e : residue x * residue x⁻¹ = 1 := by
    rw [← ReductionLiftModIdeal.residue_mul hx.le hi, mul_inv_cancel₀ h0, ReductionLiftModIdeal.residue_one]
  exact eq_inv_of_mul_eq_one_right e

end
section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma residue_eq_residue_iff {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  constructor
  · intro e
    rw [← ReductionLiftModIdeal.residue_eq_zero_iff (aux_sub_le hx hy), ReductionLiftModIdeal.residue_sub hx hy, e, sub_self]
  · exact ReductionLiftModIdeal.residue_eq_of_norm_sub_lt_one hx hy

lemma norm_add_lt_one {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  aux_add_lt hx hy

lemma norm_add_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x + y‖ ≤ 1 :=
  aux_add_le hx hy

lemma norm_sub_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x - y‖ ≤ 1 :=
  aux_sub_le hx hy

lemma norm_mul_le_one {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
  aux_mul_le hx hy

lemma norm_pow_le_one {x : F} (hx : ‖x‖ ≤ 1) (n : ℕ) : ‖x ^ n‖ ≤ 1 :=
  aux_pow_le hx n

lemma norm_mul_lt_one_of_lt_of_le {x y : F} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
    _ = ‖x‖ := mul_one _
    _ < 1 := hx

lemma norm_mul_lt_one_of_le_of_lt {x y : F} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ < 1) : ‖x * y‖ < 1 := by
  rw [norm_mul]
  calc ‖x‖ * ‖y‖ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right hx (norm_nonneg y)
    _ = ‖y‖ := one_mul _
    _ < 1 := hy

lemma residue_eval₂ {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (ε : R →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F)
    (hf : ∀ c, ‖f c‖ ≤ 1) (hε : ∀ c, ε c = residue (f c)) (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1)
    (Q : MvPolynomial σ R) : residue (MvPolynomial.eval₂ f w Q) = MvPolynomial.eval₂ ε (fun i => residue (w i)) Q := by
  induction Q using MvPolynomial.induction_on
  next a =>
    simp only [MvPolynomial.eval₂_C]
    exact (hε a).symm
  next p q hp hq =>
    simp only [MvPolynomial.eval₂_add]
    rw [ReductionLiftModIdeal.residue_add (aux_eval₂_le f hf w hw p) (aux_eval₂_le f hf w hw q), hp, hq]
  next p n hp =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    rw [ReductionLiftModIdeal.residue_mul (aux_eval₂_le f hf w hw p) (hw n), hp]

lemma norm_eval₂_le_one {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F) (hf : ∀ c, ‖f c‖ ≤ 1)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) : ‖MvPolynomial.eval₂ f w Q‖ ≤ 1 :=
  aux_eval₂_le f hf w hw Q

lemma norm_eval₂_lt_one {R : Type*} [CommSemiring R] {σ : Type*} (f : R →+* F)
    (w : σ → F) (hw : ∀ i, ‖w i‖ ≤ 1) (Q : MvPolynomial σ R) (hQ : ∀ d, ‖f (Q.coeff d)‖ < 1) :
    ‖MvPolynomial.eval₂ f w Q‖ < 1 := by
  rw [MvPolynomial.eval₂_eq]
  exact aux_sum_lt _ _ fun d _ =>
    ReductionLiftModIdeal.norm_mul_lt_one_of_lt_of_le (hQ d) (aux_prod_le _ _ fun i _ => aux_pow_le (hw i) _)

end
end Desingularization.SemistableReduction.AnalyticFrames.ReductionLiftModIdeal
