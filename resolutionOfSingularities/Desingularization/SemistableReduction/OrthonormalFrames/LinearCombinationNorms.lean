import Desingularization.SemistableReduction.OrthonormalFrames.NonzeroMinors
open scoped NNReal

namespace Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
open Matrix

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma norm_sum_lt_of_forall_norm_lt {ι : Type*} (s : Finset ι) (t : ι → E) {C : ℝ} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖t i‖ < C) : ‖∑ i ∈ s, t i‖ < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (t : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ ≤ C) : ‖∑ i ∈ s, t i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_le_norm_add_of_norm_lt {x y : E} (h : ‖y‖ < ‖x‖) : ‖x‖ ≤ ‖x + y‖ := by
  have key := IsUltrametricDist.norm_add_le_max (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at key
  rcases le_max_iff.1 key with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 h)

variable (Kc : Subfield E)

noncomputable def linearCombination {n : ℕ} (c : Fin n → Kc) (v : Fin n → E) : E := ∑ i, (c i : E) * v i

lemma linearCombination_rows_eq_vecMul {a b : ℕ} (c : Fin a → Kc) (M : Matrix (Fin a) (Fin b) Kc) (w : Fin b → E) :
    linearCombination Kc c (fun i => linearCombination Kc (M i) w) = linearCombination Kc (c ᵥ* M) w := by
  simp only [linearCombination, Matrix.vecMul, dotProduct, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma linearCombination_sub_linearCombination {n : ℕ} (c c' : Fin n → Kc) (v : Fin n → E) :
    linearCombination Kc c v - linearCombination Kc c' v = linearCombination Kc (c - c') v := by
  simp [linearCombination, sub_mul, Finset.sum_sub_distrib]

lemma linearCombination_add {n : ℕ} (c : Fin n → Kc) (v w : Fin n → E) :
    linearCombination Kc c (v + w) = linearCombination Kc c v + linearCombination Kc c w := by
  simp [linearCombination, mul_add, Finset.sum_add_distrib]

lemma linearCombination_one_apply {n : ℕ} (l : Fin n) (v : Fin n → E) : linearCombination Kc ((1 : Matrix (Fin n) (Fin n) Kc) l) v = v l := by
  classical
  simp only [linearCombination, Matrix.one_apply]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma linearCombination_zero {n : ℕ} (v : Fin n → E) : linearCombination Kc 0 v = 0 := by simp [linearCombination]

lemma mul_row_eq_vecMul {a b c : ℕ} (T : Matrix (Fin a) (Fin b) Kc) (B : Matrix (Fin b) (Fin c) Kc) (i : Fin a) :
    (T * B) i = T i ᵥ* B := by
  ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma norm_linearCombination_le_one {n : ℕ} (c : Fin n → Kc) (v : Fin n → E) (hc : ∀ i, ‖(c i : E)‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖linearCombination Kc c v‖ ≤ 1 :=
  norm_sum_le_of_forall_norm_le _ _ zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc i) (norm_nonneg _) (hv i)

lemma norm_le_norm_linearCombination_add_of_norm_lt_one {d : ℕ} (e' Δ : Fin d → E) (he' : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearCombination Kc c e'‖)
    (hΔ : ∀ i, ‖Δ i‖ < 1) : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearCombination Kc c (e' + Δ)‖ := by
  intro c l
  by_cases hc : ∀ i, (c i : E) = 0
  · rw [hc l, norm_zero]; exact norm_nonneg _
  simp only [not_forall] at hc
  obtain ⟨i1, hi1⟩ := hc
  have : Nonempty (Fin d) := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => ‖(c i : E)‖
  have hM : 0 < ‖(c i0 : E)‖ := lt_of_lt_of_le (norm_pos_iff.2 hi1) (hi0 i1)
  have h1 : ‖(c i0 : E)‖ ≤ ‖linearCombination Kc c e'‖ := he' c i0
  have h2 : ‖linearCombination Kc c Δ‖ < ‖(c i0 : E)‖ := norm_sum_lt_of_forall_norm_lt _ _ hM fun i _ => by
    rw [norm_mul]
    calc ‖(c i : E)‖ * ‖Δ i‖ ≤ ‖(c i0 : E)‖ * ‖Δ i‖ := mul_le_mul_of_nonneg_right (hi0 i) (norm_nonneg _)
      _ < ‖(c i0 : E)‖ * 1 := mul_lt_mul_of_pos_left (hΔ i) hM
      _ = _ := mul_one _
  rw [linearCombination_add]
  exact (hi0 l).trans (h1.trans (norm_le_norm_add_of_norm_lt (lt_of_lt_of_le h2 h1)))

theorem exists_orthonormal_family_dense_span {N D : ℕ} (R F : Subfield E) (hRK : R ≤ Kc) (hR : R ≤ F)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ c ∈ R, ‖x - c‖ < ε)
    (g : Fin N → E) (hg1 : ∀ k, ‖g k‖ ≤ 1)
    (hg : ∀ x : Fin N → Kc, ∀ k, ‖(x k : E)‖ ≤ ‖linearCombination Kc x g‖)
    (f : Fin D → E) (hfF : ∀ r, f r ∈ F)
    (hspan : ∀ y ∈ F, ∃ a : Fin D → E, (∀ r, a r ∈ R) ∧ y = ∑ r, a r * f r)
    (B : Matrix (Fin D) (Fin N) Kc) (hB : ∀ r, f r = linearCombination Kc (B r) g) :
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ F ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ R) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ F, ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ R) ∧ ‖y - ∑ i, c i * e i‖ < ε := by
  classical
  obtain ⟨d, T, σ, hid, hle, hBeq⟩ := exists_mul_orthonormal_rows_span B
  set P := T * B with hP
  set C := B.submatrix id σ with hC
  let e' : Fin d → E := fun i => linearCombination Kc (P i) g
  have he'o : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearCombination Kc c e'‖ := by
    intro c l
    have h1 : linearCombination Kc c e' = linearCombination Kc (c ᵥ* P) g := linearCombination_rows_eq_vecMul Kc c P g
    have h2 : (c ᵥ* P) (σ l) = c l := by
      simp only [Matrix.vecMul, dotProduct, hid, mul_ite, mul_one, mul_zero]
      simp
    rw [h1, ← h2]; exact hg _ _
  have hf' : ∀ r, f r = linearCombination Kc (C r) e' := by
    intro r
    rw [hB r, linearCombination_rows_eq_vecMul, ← mul_row_eq_vecMul, ← hBeq]
  have hlt : ∀ i r, ∃ a ∈ R, ‖(T i r : E) - a‖ < 1 / (‖f r‖ + 1) := fun i r =>
    hdense _ (T i r).2 _ (by positivity)
  choose A hAR hAT using hlt
  let Ak : Matrix (Fin d) (Fin D) Kc := Matrix.of fun i r => ⟨A i r, hRK (hAR i r)⟩
  have he'T : ∀ i, e' i = linearCombination Kc (T i) f := by
    intro i
    show linearCombination Kc (P i) g = _
    rw [hP, mul_row_eq_vecMul, ← linearCombination_rows_eq_vecMul]
    congr 1; funext r; exact (hB r).symm
  let e : Fin d → E := fun i => linearCombination Kc (Ak i) f
  let Δ : Fin d → E := fun i => e i - e' i
  have hΔ : ∀ i, ‖Δ i‖ < 1 := by
    intro i
    have h1 : Δ i = linearCombination Kc (Ak i - T i) f := by
      simp only [Δ, e]; rw [he'T, linearCombination_sub_linearCombination]
    rw [h1]
    refine norm_sum_lt_of_forall_norm_lt _ _ one_pos fun r _ => ?_
    have h2 : ((Ak i - T i) r : E) = -((T i r : E) - A i r) := by
      simp [Ak]
    rw [h2, norm_mul, norm_neg]
    have h3 := hAT i r
    have h4 : 0 < ‖f r‖ + 1 := by positivity
    rw [lt_div_iff₀ h4] at h3
    nlinarith [norm_nonneg ((T i r : E) - A i r), norm_nonneg (f r)]
  have heo : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearCombination Kc c e‖ := by
    have hsplit : e = e' + Δ := by funext i; simp [Δ]
    rw [hsplit]; exact norm_le_norm_linearCombination_add_of_norm_lt_one Kc e' Δ he'o hΔ
  have he1 : ∀ i, ‖e i‖ ≤ 1 := by
    intro i
    have h1 : ‖e' i‖ ≤ 1 := norm_linearCombination_le_one Kc _ _ (hle i) hg1
    have hsplit : e i = e' i + Δ i := by simp [Δ]
    rw [hsplit]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hΔ i).le)
  have heF : ∀ i, e i ∈ F := fun i =>
    F.sum_mem fun r _ => F.mul_mem (hR (hAR i r)) (hfF r)
  set Mm := Ak * C with hMm
  have heM : ∀ i, e i = linearCombination Kc (Mm i) e' := by
    intro i
    show linearCombination Kc (Ak i) f = _
    rw [hMm, mul_row_eq_vecMul, ← linearCombination_rows_eq_vecMul]
    congr 1; funext r; exact hf' r
  have hdet : Mm.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    apply hw0; funext l
    have h1 : linearCombination Kc w e = 0 := by
      have hw' : linearCombination Kc w e = linearCombination Kc w (fun i => linearCombination Kc (Mm i) e') := by
        congr 1; funext i; exact heM i
      rw [hw', linearCombination_rows_eq_vecMul, hw, linearCombination_zero]
    have h2 := heo w l
    rw [h1, norm_zero] at h2
    exact Subtype.ext (norm_le_zero_iff.1 h2)
  have he'e : ∀ l, e' l = linearCombination Kc (Mm⁻¹ l) e := by
    intro l
    have hl : linearCombination Kc (Mm⁻¹ l) e = linearCombination Kc (Mm⁻¹ l) (fun i => linearCombination Kc (Mm i) e') := by
      congr 1; funext i; exact heM i
    rw [hl, linearCombination_rows_eq_vecMul, ← mul_row_eq_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), linearCombination_one_apply]
  refine ⟨d, e, fun i => ⟨heF i, he1 i⟩, ?_, ?_⟩
  · intro c hc i
    exact heo (fun i => ⟨c i, hRK (hc i)⟩) i
  · intro y hy ε hε
    obtain ⟨a, haR, rfl⟩ := hspan y hy
    let ak : Fin D → Kc := fun r => ⟨a r, hRK (haR r)⟩
    have hy1 : ∑ r, a r * f r = linearCombination Kc ((ak ᵥ* C) ᵥ* Mm⁻¹) e := by
      rw [← linearCombination_rows_eq_vecMul, ← linearCombination_rows_eq_vecMul]
      show linearCombination Kc ak f = _
      congr 1; funext r
      rw [hf' r]; congr 1; funext l; exact he'e l
    set η := (ak ᵥ* C) ᵥ* Mm⁻¹
    have hlt2 : ∀ i, ∃ c ∈ R, ‖(η i : E) - c‖ < ε := fun i => hdense _ (η i).2 ε hε
    choose c hcR hcη using hlt2
    refine ⟨c, hcR, ?_⟩
    rw [hy1, linearCombination, ← Finset.sum_sub_distrib]
    refine norm_sum_lt_of_forall_norm_lt _ _ hε fun i _ => ?_
    rw [← sub_mul, norm_mul]
    calc ‖(η i : E) - c i‖ * ‖e i‖ ≤ ‖(η i : E) - c i‖ * 1 :=
          mul_le_mul_of_nonneg_left (he1 i) (norm_nonneg _)
      _ < ε := by rw [mul_one]; exact hcη i

end Desingularization.SemistableReduction.AffinoidFrames.DigitExpansions
