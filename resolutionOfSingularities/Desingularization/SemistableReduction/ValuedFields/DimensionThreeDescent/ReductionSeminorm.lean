import Desingularization.SemistableReduction.ValuedFields.ClosedLoci.ResidueMap
open Polynomial
open Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation Desingularization.SemistableReduction.RegularModels.AdditiveCurves

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem residue_eq_residue_iff {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction x = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction y ↔ ‖x - y‖ < 1 := by
  have hxy : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff hxy]

noncomputable def residueSet (S : Subfield K) : Subfield (residue K) where
  carrier := {a | ∃ z ∈ S, ‖z‖ ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction z = a}
  mul_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x * y, S.mul_mem hx hy, by rw [norm_mul]; exact mul_le_one₀ hx1 (norm_nonneg _) hy1,
      residue_mul hx1 hy1⟩
  one_mem' := ⟨1, S.one_mem, by rw [norm_one], residue_one⟩
  add_mem' := by
    rintro _ _ ⟨x, hx, hx1, rfl⟩ ⟨y, hy, hy1, rfl⟩
    exact ⟨x + y, S.add_mem hx hy, (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx1 hy1),
      residue_add hx1 hy1⟩
  zero_mem' := ⟨0, S.zero_mem, by rw [norm_zero]; exact zero_le_one, residue_zero⟩
  neg_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    exact ⟨-x, S.neg_mem hx, by rw [norm_neg]; exact hx1, residue_neg hx1⟩
  inv_mem' := by
    rintro _ ⟨x, hx, hx1, rfl⟩
    by_cases h : ‖x‖ = 1
    · have hx0 : x ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
      refine ⟨x⁻¹, S.inv_mem hx, by rw [norm_inv, h, inv_one], ?_⟩
      have h1 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction x⁻¹ * Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction x = 1 := by
        rw [← residue_mul (by rw [norm_inv, h, inv_one]) hx1, inv_mul_cancel₀ hx0, residue_one]
      exact (eq_inv_of_mul_eq_one_left h1)
    · have h0 : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction x = 0 := (residue_eq_zero_iff hx1).2 (lt_of_le_of_ne hx1 h)
      exact ⟨0, S.zero_mem, by rw [norm_zero]; exact zero_le_one, by rw [h0, inv_zero, residue_zero]⟩

theorem mem_subring {S : Subfield K} {a : residue K} : a ∈ residueSet S ↔ ∃ z ∈ S, ‖z‖ ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction z = a := Iff.rfl

theorem residue_mem_subring {S : Subfield K} {z : K} (hz : z ∈ S) (h1 : ‖z‖ ≤ 1) : Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction z ∈ residueSet S :=
  ⟨z, hz, h1, rfl⟩

theorem subring_mono {S T : Subfield K} (h : S ≤ T) : residueSet S ≤ residueSet T := by
  rintro _ ⟨z, hz, h1, rfl⟩
  exact ⟨z, h hz, h1, rfl⟩

def finiteSum (F : K[X]) (c : ℝ) : Prop := ∀ i, ‖F.coeff i‖ ≤ c

theorem seminorm_add {F G : K[X]} {c : ℝ} (hF : finiteSum F c) (hG : finiteSum G c) : finiteSum (F + G) c := fun i => by
  rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF i) (hG i))

theorem seminorm_neg {F : K[X]} {c : ℝ} (hF : finiteSum F c) : finiteSum (-F) c := fun i => by
  rw [coeff_neg, norm_neg]; exact hF i

theorem seminorm_sub {F G : K[X]} {c : ℝ} (hF : finiteSum F c) (hG : finiteSum G c) : finiteSum (F - G) c := by
  rw [sub_eq_add_neg]; exact seminorm_add hF (seminorm_neg hG)

theorem seminorm_mono {F : K[X]} {c d : ℝ} (hF : finiteSum F c) (h : c ≤ d) : finiteSum F d := fun i => (hF i).trans h

theorem seminorm_nonneg {F : K[X]} {c : ℝ} (hF : finiteSum F c) : 0 ≤ c := (norm_nonneg _).trans (hF 0)

theorem seminorm_mul {F G : K[X]} {a b : ℝ} (hF : finiteSum F a) (hG : finiteSum G b) : finiteSum (F * G) (a * b) := fun i => by
  rw [coeff_mul]
  refine Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.norm_sum_le _ _ (mul_nonneg (seminorm_nonneg hF) (seminorm_nonneg hG)) fun x _ => ?_
  rw [norm_mul]; exact mul_le_mul (hF _) (hG _) (norm_nonneg _) (seminorm_nonneg hF)

theorem seminorm_C_mul {F : K[X]} {c : ℝ} (t : K) (hF : finiteSum F c) : finiteSum (C t * F) (‖t‖ * c) := fun i => by
  rw [coeff_C_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hF i) (norm_nonneg _)

theorem seminorm_zero {c : ℝ} (hc : 0 ≤ c) : finiteSum (0 : K[X]) c := fun i => by simp [hc]

theorem seminorm_one : finiteSum (1 : K[X]) 1 := fun i => by
  rw [coeff_one]; split_ifs <;> simp

noncomputable def polynomialReduction (F : K[X]) : (residue K)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), C (Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.coeff i)) * X ^ i

theorem coeff_reduction (F : K[X]) (i : ℕ) : (polynomialReduction F).coeff i = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.coeff i) := by
  unfold polynomialReduction
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow]
  by_cases hi : i < F.natDegree + 1
  · rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_range.2 hi) h
  · rw [Finset.sum_eq_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), residue_zero]
    · intro b hb
      have : i ≠ b := by intro h; subst h; exact hi (Finset.mem_range.1 hb)
      simp [this]

theorem reduction_ext {F G : K[X]} (h : ∀ i, Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (F.coeff i) = Desingularization.SemistableReduction.RegularModels.HullDynamics.TensorValuation.restriction (G.coeff i)) : polynomialReduction F = polynomialReduction G := by
  ext i; rw [coeff_reduction, coeff_reduction, h]

theorem reduction_add {F G : K[X]} (hF : finiteSum F 1) (hG : finiteSum G 1) : polynomialReduction (F + G) = polynomialReduction F + polynomialReduction G := by
  ext i; rw [coeff_add, coeff_reduction, coeff_reduction, coeff_reduction, coeff_add, residue_add (hF i) (hG i)]

theorem reduction_neg {F : K[X]} (hF : finiteSum F 1) : polynomialReduction (-F) = -polynomialReduction F := by
  ext i; rw [coeff_neg, coeff_reduction, coeff_reduction, coeff_neg, residue_neg (hF i)]

theorem reduction_sub {F G : K[X]} (hF : finiteSum F 1) (hG : finiteSum G 1) : polynomialReduction (F - G) = polynomialReduction F - polynomialReduction G := by
  rw [sub_eq_add_neg, reduction_add hF (seminorm_neg hG), reduction_neg hG, ← sub_eq_add_neg]

theorem reduction_mul {F G : K[X]} (hF : finiteSum F 1) (hG : finiteSum G 1) : polynomialReduction (F * G) = polynomialReduction F * polynomialReduction G := by
  ext i
  rw [coeff_reduction, coeff_mul, coeff_mul,
    residue_sum _ _ fun x _ => by rw [norm_mul]; exact mul_le_one₀ (hF _) (norm_nonneg _) (hG _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [residue_mul (hF _) (hG _), coeff_reduction, coeff_reduction]

theorem reduction_eq_zero_iff {F : K[X]} (hF : finiteSum F 1) : polynomialReduction F = 0 ↔ ∀ i, ‖F.coeff i‖ < 1 := by
  constructor
  · intro h i
    have := congrArg (fun P => P.coeff i) h
    simp only [coeff_reduction, coeff_zero] at this
    exact (residue_eq_zero_iff (hF i)).1 this
  · intro h; ext i; rw [coeff_reduction, coeff_zero]; exact (residue_eq_zero_iff (hF i)).2 (h i)

theorem reduction_monic {F : K[X]} (hF : F.Monic) : (polynomialReduction F).Monic ∧ (polynomialReduction F).natDegree = F.natDegree := by
  have hc : (polynomialReduction F).coeff F.natDegree = 1 := by
    rw [coeff_reduction, hF.coeff_natDegree, residue_one]
  have hle : (polynomialReduction F).natDegree ≤ F.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_reduction, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), residue_zero]
  have heq : (polynomialReduction F).natDegree = F.natDegree :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, heq, hc], heq⟩

theorem div_zero {k : Type*} [Field k] {Q m R : k[X]} (hm : m.Monic) (h : Q * m + R = 0)
    (hR : R.degree < m.degree) : Q = 0 ∧ R = 0 := by
  by_cases hQ : Q = 0
  · subst hQ; simp at h; exact ⟨rfl, h⟩
  · exfalso
    have hR' : R = -(Q * m) := eq_neg_of_add_eq_zero_right h
    have hd : (Q * m).degree = Q.degree + m.degree := degree_mul
    have hQd : 0 ≤ Q.degree := zero_le_degree_iff.2 hQ
    rw [hR', degree_neg, hd] at hR
    have : m.degree ≤ Q.degree + m.degree := le_add_of_nonneg_left hQd
    exact absurd (this.trans_lt hR) (lt_irrefl _)

theorem seminorm_div {Mo Q R F : K[X]} (hM : Mo.Monic) (hM1 : finiteSum Mo 1) (hF : F = Q * Mo + R)
    (hR : R.degree < Mo.degree) {c : ℝ} (hc : 0 ≤ c) (hFc : finiteSum F c) : finiteSum Q c ∧ finiteSum R c := by
  classical
  set s : Finset K := (Finset.range (Q.natDegree + 1)).image Q.coeff ∪
    (Finset.range (R.natDegree + 1)).image R.coeff with hs
  have hne : s.Nonempty := ⟨Q.coeff 0, Finset.mem_union_left _
    (Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos _), rfl⟩)⟩
  obtain ⟨t, ht, htmax⟩ := Finset.exists_max_image s (fun z => ‖z‖) hne
  have hQt : ∀ i, ‖Q.coeff i‖ ≤ ‖t‖ := fun i => by
    by_cases hi : i ≤ Q.natDegree
    · exact htmax _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _
  have hRt : ∀ i, ‖R.coeff i‖ ≤ ‖t‖ := fun i => by
    by_cases hi : i ≤ R.natDegree
    · exact htmax _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩))
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]; exact norm_nonneg _
  by_cases htc : ‖t‖ ≤ c
  · exact ⟨fun i => (hQt i).trans htc, fun i => (hRt i).trans htc⟩
  exfalso
  push_neg at htc
  have ht0 : t ≠ 0 := by intro h; rw [h, norm_zero] at htc; linarith
  have htn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  set Q' := C t⁻¹ * Q
  set R' := C t⁻¹ * R
  have hQ' : finiteSum Q' 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ htn).2 (hQt i)
  have hR' : finiteSum R' 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ htn).2 (hRt i)
  have hF' : C t⁻¹ * F = Q' * Mo + R' := by rw [hF]; ring
  have hsmall : ∀ i, ‖(C t⁻¹ * F).coeff i‖ < 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_lt_one₀ htn).2 ((hFc i).trans_lt htc)
  have hF1 : finiteSum (C t⁻¹ * F) 1 := fun i => (hsmall i).le
  have h0 : polynomialReduction (C t⁻¹ * F) = 0 := (reduction_eq_zero_iff hF1).2 hsmall
  rw [hF', reduction_add (by simpa using seminorm_mul hQ' hM1) hR', reduction_mul hQ' hM1] at h0
  obtain ⟨hmon, hdeg⟩ := reduction_monic hM
  have hRd : (polynomialReduction R').degree < (polynomialReduction Mo).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_reduction, coeff_C_mul]
    have : R.coeff m = 0 := by
      apply coeff_eq_zero_of_degree_lt
      rw [degree_eq_natDegree hM.ne_zero] at hR
      exact lt_of_lt_of_le hR (by exact_mod_cast hm)
    rw [this, mul_zero, residue_zero]
  obtain ⟨hq0, hr0⟩ := div_zero hmon h0 hRd
  rw [hs, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · have := congrArg (fun P => P.coeff i) hq0
    simp only [coeff_reduction, coeff_zero, Q', coeff_C_mul, inv_mul_cancel₀ ht0, residue_one] at this
    exact one_ne_zero this
  · have := congrArg (fun P => P.coeff i) hr0
    simp only [coeff_reduction, coeff_zero, R', coeff_C_mul, inv_mul_cancel₀ ht0, residue_one] at this
    exact one_ne_zero this

end Desingularization.SemistableReduction.RegularModels.AdditiveNormalForm.AlmostInvariantElements
