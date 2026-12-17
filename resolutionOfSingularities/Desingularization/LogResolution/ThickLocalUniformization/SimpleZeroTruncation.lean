import Desingularization.LogResolution.ThickLocalUniformization.PresentedFunctionValues
import Desingularization.LogResolution.ThickLocalUniformization.TruncatedJacobian
open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

theorem exists_pos_lt_one_forall_le_of_lt_one {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i < 1) : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i, f i ≤ R := by
  have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ i, f i ≤ R := eventually_all.2 fun i =>
    Filter.mem_of_superset (Ioo_mem_nhdsLT (hf i)) fun R hR => hR.1.le
  obtain ⟨R, hR, h0, h2⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨R, h0, h2, hR⟩

theorem eval_aeval {τ τ' : Type} (x : τ' → Ω) (u : τ → MvPolynomial τ' Ω) (G : MvPolynomial τ Ω) :
    eval x (aeval u G) = eval (fun i => eval x (u i)) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X, eval_X]

theorem linearForm_piSingle_one {σ : Type} {m : ℕ} (W : Fin m → MvPolynomial σ Ω) (i : Fin m) : linearForm W (Pi.single i 1) = W i := by
  unfold linearForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem sum_C_adjugate_mul_linearForm {σ : Type} {m : ℕ} (W : Fin m → MvPolynomial σ Ω) (A : Matrix (Fin m) (Fin m) Ω) (j : Fin m) :
    ∑ k, C (A.adjugate j k) * linearForm W (A k) = C A.det * W j := by
  have h : ∀ a, ∑ k, A.adjugate j k * A k a = if j = a then A.det else 0 := fun a => by
    have := congrFun (congrFun (Matrix.adjugate_mul A) j) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [linearForm, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem exists_truncation_approximating_isSimpleZero (S : PowerSeriesSystem κ L) (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : S.IsSimpleZero y) (hθ : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) {c β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∃ (M : ℕ) (t : Fin S.m → Ω), (∀ i, t i ∈ L) ∧ c * θ ^ (M + 1) ≤ β ∧ (∀ k, ‖eval (truncatedValues S M t) (mappedEquation S k)‖ ≤ β) ∧
      ‖(S.jacobian y).det‖ / 2 ≤ ‖(truncatedJacobian S M t).det‖ ∧ ∀ i, ‖y i - t i‖ < r := by
  have hδ : 0 < ‖(S.jacobian y).det‖ := norm_pos_iff.2 hy.2.2.2
  have e1 : ∀ᶠ M : ℕ in atTop, c * θ ^ (M + 1) < β := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)).const_mul c
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hβ)
  have e2 : ∀ᶠ M : ℕ in atTop, ∀ k, ‖eval (truncatedValues S M y) (mappedEquation S k)‖ < β := eventually_all.2 fun k => by
    have := (((continuous_eval (mappedEquation S k)).tendsto _).comp (tendsto_truncatedValues S hc h0 h1 y hθ)).norm
    have hz : eval (Sum.elim y (S.seriesValue y)) (mappedEquation S k) = 0 := by rw [mappedEquation, eval_map]; exact hy.2.2.1 k
    rw [hz, norm_zero] at this
    exact this.eventually (gt_mem_nhds hβ)
  have e3 : ∀ᶠ M : ℕ in atTop, ‖(S.jacobian y).det‖ / 2 < ‖(truncatedJacobian S M y).det‖ := by
    have := (((continuous_id.matrix_det).tendsto _).comp (tendsto_truncatedJacobian S hc h0 h1 y hθ)).norm
    exact this.eventually (lt_mem_nhds (by simp only [id]; linarith))
  obtain ⟨M, a1, a2, a3⟩ := (e1.and (e2.and e3)).exists
  have f2 : ∀ᶠ t in 𝓝 y, ∀ k, ‖eval (truncatedValues S M t) (mappedEquation S k)‖ < β := eventually_all.2 fun k =>
    ((continuous_eval_comp (mappedEquation S k) (continuous_truncatedValues S M)).norm.tendsto y).eventually (gt_mem_nhds (a2 k))
  have f3 : ∀ᶠ t in 𝓝 y, ‖(S.jacobian y).det‖ / 2 < ‖(truncatedJacobian S M t).det‖ :=
    ((continuous_truncatedJacobian S M).matrix_det.norm.tendsto y).eventually (lt_mem_nhds a3)
  have f4 : ∀ᶠ t in 𝓝 y, ∀ i, ‖y i - t i‖ < r := eventually_all.2 fun i =>
    ((continuous_const.sub (continuous_apply i)).norm.tendsto y).eventually (gt_mem_nhds (by simpa using hr))
  have hcl : y ∈ closure (Set.pi Set.univ fun _ : Fin S.m => (L : Set Ω)) := mem_closure_pi.2 fun i _ => hy.1 i
  obtain ⟨t, ht, b2, b3, b4⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually (f2.and (f3.and f4))).exists
  exact ⟨M, t, fun i => ht i trivial, a1.le, fun k => (b2 k).le, b3.le, b4⟩

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
