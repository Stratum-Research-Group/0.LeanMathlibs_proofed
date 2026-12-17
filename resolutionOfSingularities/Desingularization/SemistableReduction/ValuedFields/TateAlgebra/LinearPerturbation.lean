import Desingularization.SemistableReduction.ValuedFields.TateAlgebra.BorderedMatrix
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
open Matrix

variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma norm_sum_lt {ι : Type*} (s : Finset ι) (t : ι → E) {C : ℝ} (hC : 0 < C)
    (h : ∀ i ∈ s, ‖t i‖ < C) : ‖∑ i ∈ s, t i‖ < C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma norm_sum_le {ι : Type*} (s : Finset ι) (t : ι → E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖t i‖ ≤ C) : ‖∑ i ∈ s, t i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_add_ge {x y : E} (h : ‖y‖ < ‖x‖) : ‖x‖ ≤ ‖x + y‖ := by
  have := IsUltrametricDist.norm_add_le_max (x + y) (-y)
  rw [add_neg_cancel_right, norm_neg] at this
  rcases le_max_iff.1 this with h1 | h1
  · exact h1
  · exact absurd h1 (not_le.2 h)

variable (Kc : Subfield E)

noncomputable def linearPart {n : ℕ} (c : Fin n → Kc) (v : Fin n → E) : E := ∑ i, (c i : E) * v i

lemma linearForm_comp {a b : ℕ} (c : Fin a → Kc) (M : Matrix (Fin a) (Fin b) Kc) (w : Fin b → E) :
    linearPart Kc c (fun i => linearPart Kc (M i) w) = linearPart Kc (c ᵥ* M) w := by
  simp only [linearPart, Matrix.vecMul, dotProduct, Finset.mul_sum]
  push_cast
  simp only [Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

lemma linearForm_sub {n : ℕ} (c c' : Fin n → Kc) (v : Fin n → E) :
    linearPart Kc c v - linearPart Kc c' v = linearPart Kc (c - c') v := by
  simp [linearPart, sub_mul, Finset.sum_sub_distrib]

lemma linearForm_add {n : ℕ} (c : Fin n → Kc) (v w : Fin n → E) :
    linearPart Kc c (v + w) = linearPart Kc c v + linearPart Kc c w := by
  simp [linearPart, mul_add, Finset.sum_add_distrib]

lemma linearForm_one {n : ℕ} (l : Fin n) (v : Fin n → E) : linearPart Kc ((1 : Matrix (Fin n) (Fin n) Kc) l) v = v l := by
  classical
  simp only [linearPart, Matrix.one_apply]
  rw [Finset.sum_eq_single l (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

lemma linearForm_zero {n : ℕ} (v : Fin n → E) : linearPart Kc 0 v = 0 := by simp [linearPart]

lemma row_mul {a b c : ℕ} (T : Matrix (Fin a) (Fin b) Kc) (B : Matrix (Fin b) (Fin c) Kc) (i : Fin a) :
    (T * B) i = T i ᵥ* B := by
  ext k; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma norm_linearForm_le {n : ℕ} (c : Fin n → Kc) (v : Fin n → E) (hc : ∀ i, ‖(c i : E)‖ ≤ 1)
    (hv : ∀ i, ‖v i‖ ≤ 1) : ‖linearPart Kc c v‖ ≤ 1 :=
  norm_sum_le _ _ zero_le_one fun i _ => by
    rw [norm_mul]; exact mul_le_one₀ (hc i) (norm_nonneg _) (hv i)

lemma isOrthogonal_of_perturbation {d : ℕ} (e' Δ : Fin d → E) (he' : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearPart Kc c e'‖)
    (hΔ : ∀ i, ‖Δ i‖ < 1) : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearPart Kc c (e' + Δ)‖ := by
  intro c l
  by_cases hc : ∀ i, (c i : E) = 0
  · rw [hc l, norm_zero]; exact norm_nonneg _
  simp only [not_forall] at hc
  obtain ⟨i1, hi1⟩ := hc
  have : Nonempty (Fin d) := ⟨i1⟩
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun i => ‖(c i : E)‖
  have hM : 0 < ‖(c i0 : E)‖ := lt_of_lt_of_le (norm_pos_iff.2 hi1) (hi0 i1)
  have h1 : ‖(c i0 : E)‖ ≤ ‖linearPart Kc c e'‖ := he' c i0
  have h2 : ‖linearPart Kc c Δ‖ < ‖(c i0 : E)‖ := norm_sum_lt _ _ hM fun i _ => by
    rw [norm_mul]
    calc ‖(c i : E)‖ * ‖Δ i‖ ≤ ‖(c i0 : E)‖ * ‖Δ i‖ := mul_le_mul_of_nonneg_right (hi0 i) (norm_nonneg _)
      _ < ‖(c i0 : E)‖ * 1 := mul_lt_mul_of_pos_left (hΔ i) hM
      _ = _ := mul_one _
  rw [linearForm_add]
  exact (hi0 l).trans (h1.trans (norm_add_ge (lt_of_lt_of_le h2 h1)))

theorem exists_of_components {N D : ℕ} (R F : Subfield E) (hRK : R ≤ Kc) (hR : R ≤ F)
    (hdense : ∀ x ∈ Kc, ∀ ε : ℝ, 0 < ε → ∃ c ∈ R, ‖x - c‖ < ε)
    (g : Fin N → E) (hg1 : ∀ k, ‖g k‖ ≤ 1)
    (hg : ∀ x : Fin N → Kc, ∀ k, ‖(x k : E)‖ ≤ ‖linearPart Kc x g‖)
    (f : Fin D → E) (hfF : ∀ r, f r ∈ F)
    (hspan : ∀ y ∈ F, ∃ a : Fin D → E, (∀ r, a r ∈ R) ∧ y = ∑ r, a r * f r)
    (B : Matrix (Fin D) (Fin N) Kc) (hB : ∀ r, f r = linearPart Kc (B r) g) :
    ∃ (d : ℕ) (e : Fin d → E), (∀ i, e i ∈ F ∧ ‖e i‖ ≤ 1) ∧
      (∀ c : Fin d → E, (∀ i, c i ∈ R) → ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * e i'‖) ∧
      ∀ y ∈ F, ∀ ε : ℝ, 0 < ε → ∃ c : Fin d → E, (∀ i, c i ∈ R) ∧ ‖y - ∑ i, c i * e i‖ < ε := by
  classical
  obtain ⟨d, T, σ, hid, hle, hBeq⟩ := exists_ge B
  set P := T * B with hP
  set C := B.submatrix id σ with hC
  let e' : Fin d → E := fun i => linearPart Kc (P i) g
  have he'o : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearPart Kc c e'‖ := by
    intro c l
    have h1 : linearPart Kc c e' = linearPart Kc (c ᵥ* P) g := linearForm_comp Kc c P g
    have h2 : (c ᵥ* P) (σ l) = c l := by
      simp only [Matrix.vecMul, dotProduct, hid, mul_ite, mul_one, mul_zero]
      simp
    rw [h1, ← h2]; exact hg _ _
  have hf' : ∀ r, f r = linearPart Kc (C r) e' := by
    intro r
    rw [hB r, linearForm_comp, ← row_mul, ← hBeq]
  have hlt : ∀ i r, ∃ a ∈ R, ‖(T i r : E) - a‖ < 1 / (‖f r‖ + 1) := fun i r =>
    hdense _ (T i r).2 _ (by positivity)
  choose A hAR hAT using hlt
  let Ak : Matrix (Fin d) (Fin D) Kc := Matrix.of fun i r => ⟨A i r, hRK (hAR i r)⟩
  have he'T : ∀ i, e' i = linearPart Kc (T i) f := by
    intro i
    show linearPart Kc (P i) g = _
    rw [hP, row_mul, ← linearForm_comp]
    congr 1; funext r; exact (hB r).symm
  let e : Fin d → E := fun i => linearPart Kc (Ak i) f
  let Δ : Fin d → E := fun i => e i - e' i
  have hΔ : ∀ i, ‖Δ i‖ < 1 := by
    intro i
    have h1 : Δ i = linearPart Kc (Ak i - T i) f := by
      simp only [Δ, e]; rw [he'T, linearForm_sub]
    rw [h1]
    refine norm_sum_lt _ _ one_pos fun r _ => ?_
    have h2 : ((Ak i - T i) r : E) = -((T i r : E) - A i r) := by
      simp [Ak]
    rw [h2, norm_mul, norm_neg]
    have h3 := hAT i r
    have h4 : 0 < ‖f r‖ + 1 := by positivity
    rw [lt_div_iff₀ h4] at h3
    nlinarith [norm_nonneg ((T i r : E) - A i r), norm_nonneg (f r)]
  have heo : ∀ c : Fin d → Kc, ∀ l, ‖(c l : E)‖ ≤ ‖linearPart Kc c e‖ := by
    have : e = e' + Δ := by funext i; simp [Δ]
    rw [this]; exact isOrthogonal_of_perturbation Kc e' Δ he'o hΔ
  have he1 : ∀ i, ‖e i‖ ≤ 1 := by
    intro i
    have h1 : ‖e' i‖ ≤ 1 := norm_linearForm_le Kc _ _ (hle i) hg1
    have : e i = e' i + Δ i := by simp [Δ]
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hΔ i).le)
  have heF : ∀ i, e i ∈ F := fun i =>
    F.sum_mem fun r _ => F.mul_mem (hR (hAR i r)) (hfF r)
  set Mm := Ak * C with hMm
  have heM : ∀ i, e i = linearPart Kc (Mm i) e' := by
    intro i
    show linearPart Kc (Ak i) f = _
    rw [hMm, row_mul, ← linearForm_comp]
    congr 1; funext r; exact hf' r
  have hdet : Mm.det ≠ 0 := by
    intro h
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
    apply hw0; funext l
    have h1 : linearPart Kc w e = 0 := by
      have : linearPart Kc w e = linearPart Kc w (fun i => linearPart Kc (Mm i) e') := by
        congr 1; funext i; exact heM i
      rw [this, linearForm_comp, hw, linearForm_zero]
    have h2 := heo w l
    rw [h1, norm_zero] at h2
    exact Subtype.ext (norm_le_zero_iff.1 h2)
  have he'e : ∀ l, e' l = linearPart Kc (Mm⁻¹ l) e := by
    intro l
    have : linearPart Kc (Mm⁻¹ l) e = linearPart Kc (Mm⁻¹ l) (fun i => linearPart Kc (Mm i) e') := by
      congr 1; funext i; exact heM i
    rw [this, linearForm_comp, ← row_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), linearForm_one]
  refine ⟨d, e, fun i => ⟨heF i, he1 i⟩, ?_, ?_⟩
  · intro c hc i
    exact heo (fun i => ⟨c i, hRK (hc i)⟩) i
  · intro y hy ε hε
    obtain ⟨a, haR, rfl⟩ := hspan y hy
    let ak : Fin D → Kc := fun r => ⟨a r, hRK (haR r)⟩
    have hy1 : ∑ r, a r * f r = linearPart Kc ((ak ᵥ* C) ᵥ* Mm⁻¹) e := by
      rw [← linearForm_comp, ← linearForm_comp]
      show linearPart Kc ak f = _
      congr 1; funext r
      rw [hf' r]; congr 1; funext l; exact he'e l
    set η := (ak ᵥ* C) ᵥ* Mm⁻¹
    have hlt : ∀ i, ∃ c ∈ R, ‖(η i : E) - c‖ < ε := fun i => hdense _ (η i).2 ε hε
    choose c hcR hcη using hlt
    refine ⟨c, hcR, ?_⟩
    rw [hy1, linearPart, ← Finset.sum_sub_distrib]
    refine norm_sum_lt _ _ hε fun i _ => ?_
    rw [← sub_mul, norm_mul]
    calc ‖(η i : E) - c i‖ * ‖e i‖ ≤ ‖(η i : E) - c i‖ * 1 :=
          mul_le_mul_of_nonneg_left (he1 i) (norm_nonneg _)
      _ < ε := by rw [mul_one]; exact hcη i

end Desingularization.SemistableReduction.RegularModels.AffineSemistableModels.ProductPolynomials
