import Desingularization.SemistableReduction.TaylorPolydiscs.ValuationResidue
open Polynomial
open Desingularization.SemistableReduction.UniversalPolydiscs.ProjectiveTensorNorm Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements

variable {K : Type u} [NormedField K] [IsUltrametricDist K]

theorem residue_eq_residue_iff {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : residue x = residue y ↔ ‖x - y‖ < 1 := by
  have hxy : ‖x - y‖ ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx (by rw [norm_neg]; exact hy))
  rw [← sub_eq_zero, ← residue_sub hx hy, residue_eq_zero_iff hxy]

noncomputable def residueSubfield (S : Subfield K) : Subfield (Desingularization.NonarchimedeanAnalysis.NormResidueField K) where
  carrier := {a | ∃ z ∈ S, ‖z‖ ≤ 1 ∧ residue z = a}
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
      have h1 : residue x⁻¹ * residue x = 1 := by
        rw [← residue_mul (by rw [norm_inv, h, inv_one]) hx1, inv_mul_cancel₀ hx0, residue_one]
      exact (eq_inv_of_mul_eq_one_left h1)
    · have h0 : residue x = 0 := (residue_eq_zero_iff hx1).2 (lt_of_le_of_ne hx1 h)
      exact ⟨0, S.zero_mem, by rw [norm_zero]; exact zero_le_one, by rw [h0, inv_zero, residue_zero]⟩

theorem mem_residueSubfield {S : Subfield K} {a : Desingularization.NonarchimedeanAnalysis.NormResidueField K} : a ∈ residueSubfield S ↔ ∃ z ∈ S, ‖z‖ ≤ 1 ∧ residue z = a := Iff.rfl

theorem residue_mem_residueSubfield {S : Subfield K} {z : K} (hz : z ∈ S) (h1 : ‖z‖ ≤ 1) : residue z ∈ residueSubfield S :=
  ⟨z, hz, h1, rfl⟩

theorem residueSubfield_mono {S T : Subfield K} (h : S ≤ T) : residueSubfield S ≤ residueSubfield T := by
  rintro _ ⟨z, hz, h1, rfl⟩; exact ⟨z, h hz, h1, rfl⟩

def CoeffNormLe (F : K[X]) (c : ℝ) : Prop := ∀ i, ‖F.coeff i‖ ≤ c

theorem coeffNormLe_add {F G : K[X]} {c : ℝ} (hF : CoeffNormLe F c) (hG : CoeffNormLe G c) : CoeffNormLe (F + G) c := fun i => by
  rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hF i) (hG i))

theorem coeffNormLe_neg {F : K[X]} {c : ℝ} (hF : CoeffNormLe F c) : CoeffNormLe (-F) c := fun i => by
  rw [coeff_neg, norm_neg]; exact hF i

theorem coeffNormLe_sub {F G : K[X]} {c : ℝ} (hF : CoeffNormLe F c) (hG : CoeffNormLe G c) : CoeffNormLe (F - G) c := by
  rw [sub_eq_add_neg]; exact coeffNormLe_add hF (coeffNormLe_neg hG)

theorem coeffNormLe_mono {F : K[X]} {c d : ℝ} (hF : CoeffNormLe F c) (h : c ≤ d) : CoeffNormLe F d := fun i => (hF i).trans h

theorem nonneg_of_coeffNormLe {F : K[X]} {c : ℝ} (hF : CoeffNormLe F c) : 0 ≤ c := (norm_nonneg _).trans (hF 0)

theorem coeffNormLe_mul {F G : K[X]} {a b : ℝ} (hF : CoeffNormLe F a) (hG : CoeffNormLe G b) : CoeffNormLe (F * G) (a * b) := fun i => by
  rw [coeff_mul]
  refine norm_sum_le_of_norm_le _ _ (mul_nonneg (nonneg_of_coeffNormLe hF) (nonneg_of_coeffNormLe hG)) fun x _ => ?_
  rw [norm_mul]; exact mul_le_mul (hF _) (hG _) (norm_nonneg _) (nonneg_of_coeffNormLe hF)

theorem coeffNormLe_C_mul {F : K[X]} {c : ℝ} (t : K) (hF : CoeffNormLe F c) : CoeffNormLe (C t * F) (‖t‖ * c) := fun i => by
  rw [coeff_C_mul, norm_mul]; exact mul_le_mul_of_nonneg_left (hF i) (norm_nonneg _)

theorem coeffNormLe_zero {c : ℝ} (hc : 0 ≤ c) : CoeffNormLe (0 : K[X]) c := fun i => by simp [hc]

theorem coeffNormLe_one : CoeffNormLe (1 : K[X]) 1 := fun i => by
  rw [coeff_one]; split_ifs <;> simp

noncomputable def residuePolynomial (F : K[X]) : (Desingularization.NonarchimedeanAnalysis.NormResidueField K)[X] :=
  ∑ i ∈ Finset.range (F.natDegree + 1), C (residue (F.coeff i)) * X ^ i

theorem coeff_residuePolynomial (F : K[X]) (i : ℕ) : (residuePolynomial F).coeff i = residue (F.coeff i) := by
  unfold residuePolynomial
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

theorem residuePolynomial_eq_of_residue_coeff_eq {F G : K[X]} (h : ∀ i, residue (F.coeff i) = residue (G.coeff i)) : residuePolynomial F = residuePolynomial G := by
  ext i; rw [coeff_residuePolynomial, coeff_residuePolynomial, h]

theorem residuePolynomial_add {F G : K[X]} (hF : CoeffNormLe F 1) (hG : CoeffNormLe G 1) : residuePolynomial (F + G) = residuePolynomial F + residuePolynomial G := by
  ext i; rw [coeff_add, coeff_residuePolynomial, coeff_residuePolynomial, coeff_residuePolynomial, coeff_add, residue_add (hF i) (hG i)]

theorem residuePolynomial_neg {F : K[X]} (hF : CoeffNormLe F 1) : residuePolynomial (-F) = -residuePolynomial F := by
  ext i; rw [coeff_neg, coeff_residuePolynomial, coeff_residuePolynomial, coeff_neg, residue_neg (hF i)]

theorem residuePolynomial_sub {F G : K[X]} (hF : CoeffNormLe F 1) (hG : CoeffNormLe G 1) : residuePolynomial (F - G) = residuePolynomial F - residuePolynomial G := by
  rw [sub_eq_add_neg, residuePolynomial_add hF (coeffNormLe_neg hG), residuePolynomial_neg hG, ← sub_eq_add_neg]

theorem residuePolynomial_mul {F G : K[X]} (hF : CoeffNormLe F 1) (hG : CoeffNormLe G 1) : residuePolynomial (F * G) = residuePolynomial F * residuePolynomial G := by
  ext i
  rw [coeff_residuePolynomial, coeff_mul, coeff_mul,
    residue_sum _ _ fun x _ => by rw [norm_mul]; exact mul_le_one₀ (hF _) (norm_nonneg _) (hG _)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [residue_mul (hF _) (hG _), coeff_residuePolynomial, coeff_residuePolynomial]

theorem residuePolynomial_eq_zero_iff {F : K[X]} (hF : CoeffNormLe F 1) : residuePolynomial F = 0 ↔ ∀ i, ‖F.coeff i‖ < 1 := by
  constructor
  · intro h i
    have := congrArg (fun P => P.coeff i) h
    simp only [coeff_residuePolynomial, coeff_zero] at this
    exact (residue_eq_zero_iff (hF i)).1 this
  · intro h; ext i; rw [coeff_residuePolynomial, coeff_zero]; exact (residue_eq_zero_iff (hF i)).2 (h i)

theorem residuePolynomial_monic_of_monic {F : K[X]} (hF : F.Monic) : (residuePolynomial F).Monic ∧ (residuePolynomial F).natDegree = F.natDegree := by
  have hc : (residuePolynomial F).coeff F.natDegree = 1 := by
    rw [coeff_residuePolynomial, hF.coeff_natDegree, residue_one]
  have hle : (residuePolynomial F).natDegree ≤ F.natDegree := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    rw [coeff_residuePolynomial, coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hn), residue_zero]
  have heq : (residuePolynomial F).natDegree = F.natDegree :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hc]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, heq, hc], heq⟩

theorem eq_zero_of_mul_monic_add_eq_zero {k : Type*} [Field k] {Q m R : k[X]} (hm : m.Monic) (h : Q * m + R = 0)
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

theorem coeffNormLe_quotient_and_remainder {Mo Q R F : K[X]} (hM : Mo.Monic) (hM1 : CoeffNormLe Mo 1) (hF : F = Q * Mo + R)
    (hR : R.degree < Mo.degree) {c : ℝ} (hc : 0 ≤ c) (hFc : CoeffNormLe F c) : CoeffNormLe Q c ∧ CoeffNormLe R c := by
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
  have hQ' : CoeffNormLe Q' 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ htn).2 (hQt i)
  have hR' : CoeffNormLe R' 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_le_one₀ htn).2 (hRt i)
  have hF' : C t⁻¹ * F = Q' * Mo + R' := by rw [hF]; ring
  have hsmall : ∀ i, ‖(C t⁻¹ * F).coeff i‖ < 1 := fun i => by
    rw [coeff_C_mul, norm_mul, norm_inv]
    exact (inv_mul_lt_one₀ htn).2 ((hFc i).trans_lt htc)
  have hF1 : CoeffNormLe (C t⁻¹ * F) 1 := fun i => (hsmall i).le
  have h0 : residuePolynomial (C t⁻¹ * F) = 0 := (residuePolynomial_eq_zero_iff hF1).2 hsmall
  rw [hF', residuePolynomial_add (by simpa using coeffNormLe_mul hQ' hM1) hR', residuePolynomial_mul hQ' hM1] at h0
  obtain ⟨hmon, hdeg⟩ := residuePolynomial_monic_of_monic hM
  have hRd : (residuePolynomial R').degree < (residuePolynomial Mo).degree := by
    rw [degree_eq_natDegree hmon.ne_zero, hdeg]
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_residuePolynomial, coeff_C_mul]
    have : R.coeff m = 0 := by
      apply coeff_eq_zero_of_degree_lt
      rw [degree_eq_natDegree hM.ne_zero] at hR
      exact lt_of_lt_of_le hR (by exact_mod_cast hm)
    rw [this, mul_zero, residue_zero]
  obtain ⟨hq0, hr0⟩ := eq_zero_of_mul_monic_add_eq_zero hmon h0 hRd
  rw [hs, Finset.mem_union, Finset.mem_image, Finset.mem_image] at ht
  rcases ht with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
  · have := congrArg (fun P => P.coeff i) hq0
    simp only [coeff_residuePolynomial, coeff_zero, Q', coeff_C_mul, inv_mul_cancel₀ ht0, residue_one] at this
    exact one_ne_zero this
  · have := congrArg (fun P => P.coeff i) hr0
    simp only [coeff_residuePolynomial, coeff_zero, R', coeff_C_mul, inv_mul_cancel₀ ht0, residue_one] at this
    exact one_ne_zero this

end Desingularization.SemistableReduction.AdditivePolynomials.NearlyInvariantElements
