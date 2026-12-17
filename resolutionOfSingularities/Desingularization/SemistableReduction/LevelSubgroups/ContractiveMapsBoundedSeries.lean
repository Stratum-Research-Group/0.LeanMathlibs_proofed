import Desingularization.SemistableReduction.LevelSubgroups.DeckGroupExhaustionsAndFlows
import Desingularization.CompleteValuedFields.TranslateSubst
import Desingularization.CompleteValuedFields.FormalPartialDeriv
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def supportVariable (I : Fin j →₀ ℕ) (h : I ≠ 0) : Fin j :=
  (Finsupp.support_nonempty_iff.2 h).choose

lemma supportVariable_mem_support (I : Fin j →₀ ℕ) (h : I ≠ 0) : supportVariable I h ∈ I.support :=
  (Finsupp.support_nonempty_iff.2 h).choose_spec

lemma add_single_one_ne_zero (l : Fin j) (J : Fin j →₀ ℕ) : J + Finsupp.single l 1 ≠ 0 := by
  intro h
  have := congrArg (fun I : Fin j →₀ ℕ => I l) h
  simp at this

noncomputable def shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun J =>
  if supportVariable (J + Finsupp.single l 1) (add_single_one_ne_zero l J) = l then coeff (J + Finsupp.single l 1) f else 0

lemma coeff_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) (J : Fin j →₀ ℕ) :
    coeff J (shiftedPart f l) = if supportVariable (J + Finsupp.single l 1) (add_single_one_ne_zero l J) = l then
      coeff (J + Finsupp.single l 1) f else 0 := rfl

lemma norm_coeff_shiftedPart_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) (J : Fin j →₀ ℕ) :
    ‖coeff J (shiftedPart f l)‖ ≤ ‖coeff (J + Finsupp.single l 1) f‖ := by
  rw [coeff_shiftedPart]; split_ifs <;> simp

lemma isBdd_shiftedPart {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (shiftedPart f l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le fun J => (norm_coeff_shiftedPart_le f l J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)

lemma supN_shiftedPart_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.supNorm (shiftedPart f l) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J =>
    (norm_coeff_shiftedPart_le f l J).trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _)

lemma supportVariable_single (l : Fin j) (h : Finsupp.single l 1 ≠ 0) : supportVariable (Finsupp.single l 1) h = l := by
  have := supportVariable_mem_support _ h
  rw [Finsupp.mem_support_iff, Finsupp.single_apply] at this
  by_contra h'
  exact this (if_neg (Ne.symm h'))

lemma constantCoeff_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (l : Fin j) :
    constantCoeff (shiftedPart f l) = coeff (Finsupp.single l 1) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftedPart]
  simp only [zero_add]
  rw [if_pos (supportVariable_single l _)]

lemma coeff_X_mul_eq_ite (l : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff I (X l * g) = if Finsupp.single l 1 ≤ I then coeff (I - Finsupp.single l 1) g else 0 := by
  rw [X_def, coeff_monomial_mul, one_mul]

theorem eq_C_add_sum_X_mul_shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    f = C (constantCoeff f) + ∑ l, X l * shiftedPart f l := by
  classical
  ext I
  rw [map_add, map_sum, coeff_C]
  simp_rw [coeff_X_mul_eq_ite, coeff_shiftedPart]
  by_cases hI : I = 0
  · subst hI
    rw [if_pos rfl, coeff_zero_eq_constantCoeff_apply]
    rw [Finset.sum_eq_zero, add_zero]
    intro l _
    rw [if_neg]
    intro h
    have := h l
    simp at this
  · rw [if_neg hI, zero_add]
    have key : ∀ l, (if Finsupp.single l 1 ≤ I then
        (if supportVariable (I - Finsupp.single l 1 + Finsupp.single l 1) (add_single_one_ne_zero l _) = l then
          coeff (I - Finsupp.single l 1 + Finsupp.single l 1) f else 0) else 0) =
        if supportVariable I hI = l then coeff I f else 0 := by
      intro l
      by_cases hl : Finsupp.single l 1 ≤ I
      · rw [if_pos hl]
        have e : I - Finsupp.single l 1 + Finsupp.single l 1 = I := tsub_add_cancel_of_le hl
        simp only [e]
      · rw [if_neg hl, if_neg]
        rintro rfl
        apply hl
        have hm := supportVariable_mem_support I hI
        rw [Finsupp.mem_support_iff] at hm
        intro m
        by_cases hm' : m = supportVariable I hI
        · subst hm'; simp; omega
        · simp [Ne.symm hm']
    rw [Finset.sum_congr rfl fun l _ => key l, Finset.sum_ite_eq]
    simp
end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {O : Subalgebra P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hO : ∀ f, f ∈ O ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f)

def IsContractive (ψ : O →+* P) : Prop :=
  (∀ f : O, ‖ψ f‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧ ∀ b : P, ψ (algebraMap P O b) = b

include hO in
lemma boundedSeries_eq_algebraMap_add_sum_X_mul_shiftedPart (f : O) : f = algebraMap P O (constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) +
    ∑ l, (⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ : O) *
      ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (isBdd_shiftedPart ((hO _).1 f.2) l)⟩ := by
  apply Subtype.ext
  simp only [Subalgebra.coe_add, Subalgebra.coe_algebraMap]
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, AddSubmonoidClass.coe_finsetSum]
  simp only [Subalgebra.coe_mul]
  exact eq_C_add_sum_X_mul_shiftedPart _

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (t : ι → P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ ≤ C) : ‖∑ i ∈ s, t i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

include hO in
theorem norm_map_sub_constantCoeff_le {ψ : O →+* P} (hψ : IsContractive ψ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r) (f : O) :
    ‖ψ f - constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)‖ ≤ r * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (hO _).1 f.2
  have hψf : ψ f = constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ∑ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ *
      ψ ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (isBdd_shiftedPart hf l)⟩ := by
    conv_lhs => rw [boundedSeries_eq_algebraMap_add_sum_X_mul_shiftedPart hO f]
    rw [map_add, hψ.2, map_sum]; simp only [map_mul]
  rw [hψf, add_sub_cancel_left]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg hr (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun l _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hX l) ((hψ.1 _).trans (supN_shiftedPart_le hf l)) (norm_nonneg _) hr

include hO in
theorem norm_map_sub_linear_part_le_sq {ψ : O →+* P} (hψ : IsContractive ψ) {r : ℝ} (hr : 0 ≤ r)
    (hX : ∀ l, ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤ r) (f : O) :
    ‖ψ f - constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) -
      ∑ l, coeff (Finsupp.single l 1) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ ≤
      r ^ 2 * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (hO _).1 f.2
  have hψf : ψ f = constantCoeff (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + ∑ l, ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ *
      ψ ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (isBdd_shiftedPart hf l)⟩ := by
    conv_lhs => rw [boundedSeries_eq_algebraMap_add_sum_X_mul_shiftedPart hO f]
    rw [map_add, hψ.2, map_sum]; simp only [map_mul]
  rw [hψf, add_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (sq_nonneg r) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun l _ => ?_
  rw [mul_comm (coeff _ _), ← mul_sub, norm_mul]
  have h1 := norm_map_sub_constantCoeff_le hO hψ hr hX ⟨shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l, (hO _).2 (isBdd_shiftedPart hf l)⟩
  simp only at h1
  rw [constantCoeff_shiftedPart] at h1
  calc _ ≤ r * (r * Desingularization.NonarchimedeanAnalysis.supNorm (shiftedPart (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) l)) := mul_le_mul (hX l) h1 (norm_nonneg _) hr
    _ ≤ r * (r * Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (supN_shiftedPart_le hf l) hr) hr
    _ = _ := by ring

noncomputable def geometricSeries (b : P) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I =>
  if ∀ m, m ≠ l → I m = 0 then b ^ I l else 0

lemma coeff_geometricSeries (b : P) (l : Fin j) (I : Fin j →₀ ℕ) :
    coeff I (geometricSeries b l) = if ∀ m, m ≠ l → I m = 0 then b ^ I l else 0 := rfl

lemma one_sub_C_mul_X_mul_geometricSeries (b : P) (l : Fin j) : (1 - C b * X l) * geometricSeries b l = 1 := by
  ext I
  rw [sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_X_mul_eq_ite, coeff_one, coeff_geometricSeries,
    coeff_geometricSeries]
  have hsub : ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = I m := fun m hm => by
    rw [Finsupp.tsub_apply, Finsupp.single_apply, if_neg (Ne.symm hm), Nat.sub_zero]
  by_cases hA : ∀ m, m ≠ l → I m = 0
  · have hA' : ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = 0 := fun m hm => by
      rw [hsub m hm, hA m hm]
    rw [if_pos hA]
    by_cases hl : I l = 0
    · have hI : I = 0 := by
        ext m; by_cases hm : m = l
        · subst hm; simpa using hl
        · simpa using hA m hm
      subst hI
      rw [if_neg, if_pos rfl]
      · simp
      · intro h; have := h l; simp at this
    · have hle : Finsupp.single l 1 ≤ I := by
        intro m; by_cases hm : m = l
        · subst hm; simp; omega
        · simp [Finsupp.single_apply, Ne.symm hm]
      have hI : I ≠ 0 := fun h => hl (by rw [h]; rfl)
      rw [if_pos hle, if_pos hA', if_neg hI]
      have : (I - Finsupp.single l 1 : Fin j →₀ ℕ) l = I l - 1 := by simp
      rw [this, ← pow_succ', Nat.sub_add_cancel (by omega), sub_self]
  · have hA' : ¬ ∀ m, m ≠ l → (I - Finsupp.single l 1 : Fin j →₀ ℕ) m = 0 := fun h =>
      hA fun m hm => by rw [← hsub m hm]; exact h m hm
    have hI : I ≠ 0 := fun h => hA fun m _ => by rw [h]; rfl
    rw [if_neg hA, if_neg hI, if_neg hA']
    split_ifs <;> simp

lemma isBdd_geometricSeries {b : P} (hb : ‖b‖ ≤ 1) (l : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (geometricSeries b l) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun I => by
    rw [coeff_geometricSeries]
    split_ifs
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hb
    · simp

include hO in
theorem norm_map_X_lt_one_of_map_algebraMap {ψ : O →+* P} (hC : ∀ b : P, ψ (algebraMap P O b) = b) (l : Fin j) :
    ‖ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩‖ < 1 := by
  set y := ψ ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩
  by_contra hy
  push Not at hy
  have hy0 : y ≠ 0 := by intro h; rw [h, norm_zero] at hy; linarith
  have hb : ‖y⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hy
  have hu : (1 - algebraMap P O y⁻¹ * ⟨X l, (hO _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩) *
      (⟨geometricSeries y⁻¹ l, (hO _).2 (isBdd_geometricSeries hb l)⟩ : O) = 1 := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, Subalgebra.coe_one,
      Subalgebra.coe_algebraMap]
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    exact one_sub_C_mul_X_mul_geometricSeries _ _
  have := congrArg ψ hu
  rw [map_mul, map_sub, map_one, map_mul, hC, inv_mul_cancel₀ hy0, sub_self, zero_mul] at this
  exact zero_ne_one this
end

end Desingularization.SemistableReduction.AnalyticFrames.ContractiveEvaluation
