import Desingularization.SemistableReduction.TaylorPolydiscs.TensorSpanAlgebraicity
open scoped NNReal
open MvPowerSeries Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_det_le_one {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) : ‖A.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h]
  · rw [one_smul, norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _
  · rw [Units.neg_smul, one_smul, norm_neg, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hA _ _

lemma norm_adjugate_le_one {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (i j : n) : ‖A.adjugate i j‖ ≤ 1 := by
  rw [Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  by_cases h : a = j
  · subst h; rw [Matrix.updateRow_self]
    by_cases hb : b = i
    · subst hb; simp
    · simp [Pi.single_apply, hb]
  · rw [Matrix.updateRow_ne h]; exact hA a b

variable {σ : Type}

noncomputable def coeffMinor {d : ℕ} (w : Fin d → MvPowerSeries σ F) (I : Fin d → (σ →₀ ℕ)) :
    Matrix (Fin d) (Fin d) F :=
  Matrix.of fun a b => coeff (I a) (w b)

lemma coeff_sum_smul {d : ℕ} (w : Fin d → MvPowerSeries σ F) (c : Fin d → F) (J : σ →₀ ℕ) :
    coeff J (∑ b, c b • w b) = ∑ b, c b * coeff J (w b) := by
  rw [map_sum]; simp [coeff_smul]

theorem exists_norm_le_norm_coeff_of_norm_det_coeffMinor_eq_one {d : ℕ} (w : Fin d → MvPowerSeries σ F) (I : Fin d → (σ →₀ ℕ))
    (hw : ∀ a b, ‖coeff (I a) (w b)‖ ≤ 1) (hdet : ‖(coeffMinor w I).det‖ = 1) (c : Fin d → F)
    (b : Fin d) : ∃ a, ‖c b‖ ≤ ‖coeff (I a) (∑ b', c b' • w b')‖ := by
  classical
  set A := coeffMinor w I
  have hdet0 : A.det ≠ 0 := by intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  have hv : ∀ a, coeff (I a) (∑ b', c b' • w b') = (A.mulVec c) a := by
    intro a; rw [coeff_sum_smul]; simp [A, coeffMinor, Matrix.mulVec, dotProduct, mul_comm]
  have hc : c = A⁻¹.mulVec (A.mulVec c) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.2 hdet0),
      Matrix.one_mulVec]
  have hinv : ∀ i j, ‖A⁻¹ i j‖ ≤ 1 := by
    intro i j
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv,
      hdet, inv_one, one_mul]
    exact norm_adjugate_le_one A (fun a b' => hw a b') i j
  have hb : ‖c b‖ = ‖∑ a, A⁻¹ b a * (A.mulVec c) a‖ := by
    conv_lhs => rw [hc]
    rfl
  obtain ⟨a, -, ha⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (t := (Finset.univ : Finset (Fin d))) ⟨b, Finset.mem_univ _⟩
    (fun a => A⁻¹ b a * (A.mulVec c) a)
  refine ⟨a, ?_⟩
  rw [hb, hv]
  refine ha.trans ?_
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hinv b a)

end

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {σ : Type}

theorem exists_norm_det_coeffMinor_eq_one : ∀ (d : ℕ) (w : Fin d → MvPowerSeries σ F), (∀ b J, ‖coeff J (w b)‖ ≤ 1) →
    (∀ (c : Fin d → F) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w b')‖) →
    ∃ I : Fin d → (σ →₀ ℕ), ‖(coeffMinor w I).det‖ = 1
  | 0, w, _, _ => ⟨Fin.elim0, by simp [coeffMinor, Matrix.det_fin_zero]⟩
  | d + 1, w, hw1, hw => by
    classical
    obtain ⟨I₀, hI₀⟩ := hw (Pi.single 0 1) 0
    have hsum : ∑ b', (Pi.single 0 1 : Fin (d + 1) → F) b' • w b' = w 0 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    rw [hsum, Pi.single_eq_same, norm_one] at hI₀
    set pv := coeff I₀ (w 0) with hpv
    have hπ : ‖pv‖ = 1 := le_antisymm (hw1 0 I₀) hI₀
    have hπ0 : pv ≠ 0 := by intro h; rw [h, norm_zero] at hπ; exact zero_ne_one hπ
    set r : Fin d → F := fun b => coeff I₀ (w b.succ) / pv with hrdef
    set w' : Fin d → MvPowerSeries σ F := fun b => w b.succ - r b • w 0 with hw'def
    have hr : ∀ b, ‖r b‖ ≤ 1 := fun b => by
      simp only [r]; rw [norm_div, hπ, div_one]; exact hw1 _ _
    have hw'1 : ∀ b J, ‖coeff J (w' b)‖ ≤ 1 := by
      intro b J
      simp only [w', map_sub, coeff_smul]
      rw [sub_eq_add_neg]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hw1 _ _) ?_)
      rw [norm_neg, norm_mul]; exact mul_le_one₀ (hr b) (norm_nonneg _) (hw1 _ _)
    have hw' : ∀ (c : Fin d → F) (b : Fin d), ∃ J, ‖c b‖ ≤ ‖coeff J (∑ b', c b' • w' b')‖ := by
      intro c b
      set c'' : Fin (d + 1) → F := Fin.cons (-∑ b', c b' * r b') c with hc''
      have heq : ∑ b', c b' • w' b' = ∑ b', c'' b' • w b' := by
        rw [Fin.sum_univ_succ]
        simp only [c'', Fin.cons_zero, Fin.cons_succ, w', smul_sub, Finset.sum_sub_distrib,
          smul_smul, neg_smul, ← Finset.sum_smul]
        abel
      obtain ⟨J, hJ⟩ := hw c'' b.succ
      exact ⟨J, by rw [heq]; simpa [c''] using hJ⟩
    obtain ⟨I', hI'⟩ := exists_norm_det_coeffMinor_eq_one d w' hw'1 hw'
    refine ⟨Fin.cons I₀ I', ?_⟩
    have hN : (coeffMinor w (Fin.cons I₀ I')).det = (coeffMinor w (Fin.cons I₀ I')).transpose.det :=
      (Matrix.det_transpose _).symm
    set N := (coeffMinor w (Fin.cons I₀ I')).transpose with hNdef
    set cv : Fin (d + 1) → F := Fin.cons 0 (fun b => -r b) with hcv
    set A : Matrix (Fin (d + 1)) (Fin (d + 1)) F := Matrix.of fun b a => N b a + cv b * N 0 a
      with hAdef
    have hA : A.det = N.det :=
      Matrix.det_eq_of_forall_row_eq_smul_add_const cv 0 (by simp [cv]) (fun i j => rfl)
    have hcol : ∀ i : Fin d, A i.succ 0 = 0 := by
      intro i
      simp only [A, N, cv, coeffMinor, r, Matrix.of_apply, Matrix.transpose_apply, Fin.cons_zero,
        Fin.cons_succ]
      rw [← hpv]; field_simp; ring
    have hsub : A.submatrix Fin.succ Fin.succ = (coeffMinor w' I').transpose := by
      ext b a
      simp only [A, N, cv, coeffMinor, w', Matrix.submatrix_apply, Matrix.of_apply, Matrix.transpose_apply,
        Fin.cons_succ, Fin.cons_zero, map_sub, coeff_smul]
      ring
    have h00 : A 0 0 = pv := by
      simp [A, N, cv, coeffMinor, pv, Function.swap]
    rw [hN, ← hA, Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp only [hcol, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, Fin.succAbove_zero, hsub,
      Matrix.det_transpose, h00]
    rw [norm_mul, norm_mul, hπ, hI']
    simp

end

end Desingularization.SemistableReduction.UniversalPolydiscs.CoeffNormBounds
