import Desingularization.SemistableReduction.ValuedFields.ArtinSchreierExtensions.JacobianEstimates
open MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.MultivariateNewton

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

noncomputable def gradientVector (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Fin n → Ω :=
  fun i => eval y (G i)

noncomputable def newtonStep (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Fin n → Ω :=
  y + (-(jacobianMatrix G y).det⁻¹) • (jacobianMatrix G y).adjugate.mulVec (gradientVector G y)

theorem jacobian_le (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, closedUnitBall w (G i)) (y : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) : ∀ i j, w (jacobianMatrix G y i j) ≤ 1 :=
  fun i j => valuation_eval_le w (coeff_pderiv (hG i) j) hy

theorem newtonStep_spec (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, closedUnitBall w (G i)) (y : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (r d : ℝ≥0) (hr : w (jacobianMatrix G y).det = r) (hr0 : r ≠ 0) (hdr : d < r)
    (hg : ∀ i, w (eval y (G i)) ≤ r * d) :
    (∀ j, w (newtonStep G y j - y j) ≤ d) ∧ (∀ i, w (eval (newtonStep G y) (G i)) ≤ d * d) ∧
    (∀ j, w (newtonStep G y j) ≤ 1) ∧ w (jacobianMatrix G (newtonStep G y)).det = r := by
  set M := jacobianMatrix G y with hM
  set c := M.det with hc
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero] at hr; exact hr0 hr.symm
  have hML := jacobian_entry_le w M (jacobian_le w G hG y hy)
  have hr1 : r ≤ 1 := hr ▸ hML.1
  have hd1 : d ≤ 1 := hdr.le.trans hr1
  set δ : Fin n → Ω := (-c⁻¹) • M.adjugate.mulVec (gradientVector G y) with hδ
  have hstep : newtonStep G y = y + δ := rfl
  have hδle : ∀ j, w (δ j) ≤ d := by
    intro j
    have h1 : δ j = -c⁻¹ * ∑ k, M.adjugate j k * gradientVector G y k := by
      simp [hδ, Matrix.mulVec, dotProduct]
    have h2 : w (∑ k, M.adjugate j k * gradientVector G y k) ≤ r * d := w.map_sum_le fun k _ => by
      rw [map_mul]; exact (mul_le_mul' (hML.2 j k) (hg k)).trans (by rw [one_mul])
    rw [h1, map_mul, Valuation.map_neg, map_inv₀, hr]
    calc r⁻¹ * w (∑ k, M.adjugate j k * gradientVector G y k) ≤ r⁻¹ * (r * d) := by gcongr
      _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  have hMδ : M.mulVec δ = -gradientVector G y := by
    rw [hδ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, neg_mul, inv_mul_cancel₀ hc0, neg_smul, one_smul]
  have hy' : ∀ j, w (newtonStep G y j) ≤ 1 := fun j => by
    rw [hstep, Pi.add_apply]; exact (w.map_add _ _).trans (max_le (hy j) ((hδle j).trans hd1))
  refine ⟨fun j => by rw [hstep, Pi.add_apply, add_sub_cancel_left]; exact hδle j, fun i => ?_, hy', ?_⟩
  · have hsum : ∑ j, eval y (pderiv j (G i)) * δ j = -eval y (G i) := by
      have := congrFun hMδ i
      simpa [Matrix.mulVec, dotProduct, hM, jacobianMatrix, gradientVector] using this
    have e : eval (newtonStep G y) (G i) = eval (y + δ) (G i) - eval y (G i) - ∑ j, eval y (pderiv j (G i)) * δ j := by
      rw [hsum, hstep]; ring
    rw [e]; exact taylor_remainder_le w (G i) (hG i) y δ hy d hd1 hδle
  · have h := jacobianDet_lipschitz w G hG y δ hy d hd1 hδle
    rw [hstep]
    refine (w.map_eq_of_sub_lt ?_).trans hr
    rw [hr]; exact lt_of_le_of_lt h hdr

noncomputable def newtonSequence (G : Fin n → MvPolynomial (Fin n) Ω) (y0 : Fin n → Ω) : ℕ → Fin n → Ω
  | 0 => y0
  | m + 1 => newtonStep G (newtonSequence G y0 m)

theorem newtonSeq_spec (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, closedUnitBall w (G i)) (y0 : Fin n → Ω)
    (hy0 : ∀ j, w (y0 j) ≤ 1) (r t : ℝ≥0) (hr : w (jacobianMatrix G y0).det = r) (hr0 : r ≠ 0) (ht : t < 1)
    (hg0 : ∀ i, w (eval y0 (G i)) ≤ r * (r * t)) (m : ℕ) :
    ((∀ j, w (newtonSequence G y0 m j) ≤ 1) ∧ w (jacobianMatrix G (newtonSequence G y0 m)).det = r ∧
      ∀ i, w (eval (newtonSequence G y0 m) (G i)) ≤ r * (r * t ^ (m + 1))) ∧
    ∀ j, w (newtonSequence G y0 (m + 1) j - newtonSequence G y0 m j) ≤ r * t ^ (m + 1) := by
  have hd : ∀ m : ℕ, r * t ^ (m + 1) < r := fun m =>
    mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hr0) (pow_lt_one₀ (by positivity) ht (by omega))
  have H : ∀ m, (∀ j, w (newtonSequence G y0 m j) ≤ 1) ∧ w (jacobianMatrix G (newtonSequence G y0 m)).det = r ∧
      ∀ i, w (eval (newtonSequence G y0 m) (G i)) ≤ r * (r * t ^ (m + 1)) := by
    intro m
    induction m with
    | zero => exact ⟨hy0, hr, fun i => by simpa [newtonSequence] using hg0 i⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4⟩ := newtonStep_spec w G hG _ ih.1 r _ ih.2.1 hr0 (hd m) ih.2.2
      refine ⟨h3, h4, fun i => (h2 i).trans ?_⟩
      have : t ^ (m + 1) * t ^ (m + 1) ≤ t ^ (m + 1 + 1) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) ht.le (by omega)
      calc r * t ^ (m + 1) * (r * t ^ (m + 1)) = r * (r * (t ^ (m + 1) * t ^ (m + 1))) := by ring
        _ ≤ _ := by gcongr
  refine ⟨H m, ?_⟩
  exact (newtonStep_spec w G hG _ (H m).1 r _ (H m).2.1 hr0 (hd m) (H m).2.2).1

theorem newtonStep_mem (S : Subfield Ω) (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, coefficient S.toSubring (G i))
    (y : Fin n → Ω) (hy : ∀ j, y j ∈ S) : ∀ j, newtonStep G y j ∈ S := by
  have hJ : ∀ i j, jacobianMatrix G y i j ∈ S.toSubring := fun i j => eval_mem_valuationSubring (coeff_pderiv (hG i) j) hy
  obtain ⟨hdet, hadj⟩ := jacobian_entry_mem (jacobianMatrix G y) hJ
  intro j
  have e : newtonStep G y j = y j + -(jacobianMatrix G y).det⁻¹ * ∑ k, (jacobianMatrix G y).adjugate j k * gradientVector G y k := by
    simp [newtonStep, Matrix.mulVec, dotProduct]
  rw [e]
  refine S.add_mem (hy j) (S.mul_mem (S.neg_mem (S.inv_mem hdet)) (S.sum_mem fun k _ => S.mul_mem (hadj j k) ?_))
  exact eval_mem_valuationSubring (hG k) hy

theorem newtonSeq_mem (S : Subfield Ω) (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, coefficient S.toSubring (G i))
    (y0 : Fin n → Ω) (hy : ∀ j, y0 j ∈ S) (m : ℕ) : ∀ j, newtonSequence G y0 m j ∈ S := by
  induction m with
  | zero => exact hy
  | succ m ih => exact newtonStep_mem S G hG _ ih

end Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.MultivariateNewton
