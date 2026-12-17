import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Valuations.JacobianValuationBounds
open MvPolynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {n : ℕ}

noncomputable def evalSystem (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Fin n → Ω :=
  fun i => eval y (G i)

noncomputable def newtonMap (G : Fin n → MvPolynomial (Fin n) Ω) (y : Fin n → Ω) : Fin n → Ω :=
  y + (-(jacobianMatrix G y).det⁻¹) • (jacobianMatrix G y).adjugate.mulVec (evalSystem G y)

theorem valuation_jacobianMatrix_le_one (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsValuationLeOne w (G i)) (y : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) : ∀ i j, w (jacobianMatrix G y i j) ≤ 1 :=
  fun i j => valuation_eval_le_one w (coeffsMem_pderiv (hG i) j) hy

theorem valuation_newtonMap_estimates (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsValuationLeOne w (G i)) (y : Fin n → Ω)
    (hy : ∀ j, w (y j) ≤ 1) (r d : ℝ≥0) (hr : w (jacobianMatrix G y).det = r) (hr0 : r ≠ 0) (hdr : d < r)
    (hg : ∀ i, w (eval y (G i)) ≤ r * d) :
    (∀ j, w (newtonMap G y j - y j) ≤ d) ∧ (∀ i, w (eval (newtonMap G y) (G i)) ≤ d * d) ∧
    (∀ j, w (newtonMap G y j) ≤ 1) ∧ w (jacobianMatrix G (newtonMap G y)).det = r := by
  set M := jacobianMatrix G y with hM
  set c := M.det with hc
  have hc0 : c ≠ 0 := by intro h; rw [h, map_zero] at hr; exact hr0 hr.symm
  have hML := valuation_det_le_one_and_adjugate_le_one w M (valuation_jacobianMatrix_le_one w G hG y hy)
  have hr1 : r ≤ 1 := hr ▸ hML.1
  have hd1 : d ≤ 1 := hdr.le.trans hr1
  set δ : Fin n → Ω := (-c⁻¹) • M.adjugate.mulVec (evalSystem G y) with hδ
  have hstep : newtonMap G y = y + δ := rfl
  have hδle : ∀ j, w (δ j) ≤ d := by
    intro j
    have h1 : δ j = -c⁻¹ * ∑ k, M.adjugate j k * evalSystem G y k := by
      simp [hδ, Matrix.mulVec, dotProduct]
    have h2 : w (∑ k, M.adjugate j k * evalSystem G y k) ≤ r * d := w.map_sum_le fun k _ => by
      rw [map_mul]; exact (mul_le_mul' (hML.2 j k) (hg k)).trans (by rw [one_mul])
    rw [h1, map_mul, Valuation.map_neg, map_inv₀, hr]
    calc r⁻¹ * w (∑ k, M.adjugate j k * evalSystem G y k) ≤ r⁻¹ * (r * d) := by gcongr
      _ = d := by rw [← mul_assoc, inv_mul_cancel₀ hr0, one_mul]
  have hMδ : M.mulVec δ = -evalSystem G y := by
    rw [hδ, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul, neg_mul, inv_mul_cancel₀ hc0, neg_smul, one_smul]
  have hy' : ∀ j, w (newtonMap G y j) ≤ 1 := fun j => by
    rw [hstep, Pi.add_apply]; exact (w.map_add _ _).trans (max_le (hy j) ((hδle j).trans hd1))
  refine ⟨fun j => by rw [hstep, Pi.add_apply, add_sub_cancel_left]; exact hδle j, fun i => ?_, hy', ?_⟩
  · have hsum : ∑ j, eval y (pderiv j (G i)) * δ j = -eval y (G i) := by
      have := congrFun hMδ i
      simpa [Matrix.mulVec, dotProduct, hM, jacobianMatrix, evalSystem] using this
    have e : eval (newtonMap G y) (G i) = eval (y + δ) (G i) - eval y (G i) - ∑ j, eval y (pderiv j (G i)) * δ j := by
      rw [hsum, hstep]; ring
    rw [e]; exact valuation_taylor_remainder_le_mul w (G i) (hG i) y δ hy d hd1 hδle
  · have h := valuation_det_jacobianMatrix_add_sub_le w G hG y δ hy d hd1 hδle
    rw [hstep]
    refine (w.map_eq_of_sub_lt ?_).trans hr
    rw [hr]; exact lt_of_le_of_lt h hdr

noncomputable def newtonSeq (G : Fin n → MvPolynomial (Fin n) Ω) (y0 : Fin n → Ω) : ℕ → Fin n → Ω
  | 0 => y0
  | m + 1 => newtonMap G (newtonSeq G y0 m)

theorem valuation_newtonSeq_estimates (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsValuationLeOne w (G i)) (y0 : Fin n → Ω)
    (hy0 : ∀ j, w (y0 j) ≤ 1) (r t : ℝ≥0) (hr : w (jacobianMatrix G y0).det = r) (hr0 : r ≠ 0) (ht : t < 1)
    (hg0 : ∀ i, w (eval y0 (G i)) ≤ r * (r * t)) (m : ℕ) :
    ((∀ j, w (newtonSeq G y0 m j) ≤ 1) ∧ w (jacobianMatrix G (newtonSeq G y0 m)).det = r ∧
      ∀ i, w (eval (newtonSeq G y0 m) (G i)) ≤ r * (r * t ^ (m + 1))) ∧
    ∀ j, w (newtonSeq G y0 (m + 1) j - newtonSeq G y0 m j) ≤ r * t ^ (m + 1) := by
  have hd : ∀ m : ℕ, r * t ^ (m + 1) < r := fun m =>
    mul_lt_of_lt_one_right (pos_iff_ne_zero.2 hr0) (pow_lt_one₀ (by positivity) ht (by omega))
  have H : ∀ m, (∀ j, w (newtonSeq G y0 m j) ≤ 1) ∧ w (jacobianMatrix G (newtonSeq G y0 m)).det = r ∧
      ∀ i, w (eval (newtonSeq G y0 m) (G i)) ≤ r * (r * t ^ (m + 1)) := by
    intro m
    induction m with
    | zero => exact ⟨hy0, hr, fun i => by simpa [newtonSeq] using hg0 i⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4⟩ := valuation_newtonMap_estimates w G hG _ ih.1 r _ ih.2.1 hr0 (hd m) ih.2.2
      refine ⟨h3, h4, fun i => (h2 i).trans ?_⟩
      have : t ^ (m + 1) * t ^ (m + 1) ≤ t ^ (m + 1 + 1) := by
        rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) ht.le (by omega)
      calc r * t ^ (m + 1) * (r * t ^ (m + 1)) = r * (r * (t ^ (m + 1) * t ^ (m + 1))) := by ring
        _ ≤ _ := by gcongr
  refine ⟨H m, ?_⟩
  exact (valuation_newtonMap_estimates w G hG _ (H m).1 r _ (H m).2.1 hr0 (hd m) (H m).2.2).1

theorem newtonMap_mem (S : Subfield Ω) (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsMem S.toSubring (G i))
    (y : Fin n → Ω) (hy : ∀ j, y j ∈ S) : ∀ j, newtonMap G y j ∈ S := by
  have hJ : ∀ i j, jacobianMatrix G y i j ∈ S.toSubring := fun i j => eval_mem_of_coeffsMem (coeffsMem_pderiv (hG i) j) hy
  obtain ⟨hdet, hadj⟩ := det_mem_and_adjugate_mem (jacobianMatrix G y) hJ
  intro j
  have e : newtonMap G y j = y j + -(jacobianMatrix G y).det⁻¹ * ∑ k, (jacobianMatrix G y).adjugate j k * evalSystem G y k := by
    simp [newtonMap, Matrix.mulVec, dotProduct]
  rw [e]
  refine S.add_mem (hy j) (S.mul_mem (S.neg_mem (S.inv_mem hdet)) (S.sum_mem fun k _ => S.mul_mem (hadj j k) ?_))
  exact eval_mem_of_coeffsMem (hG k) hy

theorem newtonSeq_mem (S : Subfield Ω) (G : Fin n → MvPolynomial (Fin n) Ω) (hG : ∀ i, CoeffsMem S.toSubring (G i))
    (y0 : Fin n → Ω) (hy : ∀ j, y0 j ∈ S) (m : ℕ) : ∀ j, newtonSeq G y0 m j ∈ S := by
  induction m with
  | zero => exact hy
  | succ m ih => exact newtonMap_mem S G hG _ ih

end Desingularization.SemistableReduction.TerminalPresentations.HenselianValuations.MultivariateHensel
