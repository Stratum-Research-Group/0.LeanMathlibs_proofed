import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.CommonRefinements
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.JacobianDeterminantMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogJacobian
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.DeterminantNormBounds
open IntermediateField Matrix
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
namespace JacobianBound

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem nnnorm_inv_entry_mul_nnnorm_det_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι Ω) (hAB : A * B = 1)
    (hA : ∀ i j, ‖A i j‖₊ ≤ 1) (i j : ι) : ‖B i j‖₊ * ‖A.det‖₊ ≤ 1 := by
  have hB : B = A⁻¹ := (Matrix.inv_eq_right_inv hAB).symm
  have hdet : A.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hAB
    rw [det_mul, h0, zero_mul, det_one] at this
    exact zero_ne_one this
  have hadj : ‖A.adjugate i j‖₊ ≤ 1 := by
    rw [adjugate_apply]
    have := nnnorm_det_le_pow_card (A.updateRow j (Pi.single i 1)) 1 (fun a b => by
      rw [updateRow_apply]
      split_ifs
      · rcases eq_or_ne b i with rfl | hb
        · simp
        · simp [hb]
      · exact hA a b)
    simpa using this
  rw [hB, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, nnnorm_mul, nnnorm_inv,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ (nnnorm_ne_zero_iff.2 hdet), one_mul]
  exact hadj

theorem nnnorm_dualDerivation_mul_expNegEps_le (hD : DualDerivationsExist k Ω (normValuation Ω)) {K : IntermediateField k Ω} (hE : HasMonomialLocalUniformization (normValuation Ω) K)
    (C : ValuationChart (normValuation Ω) K) {d : C.CoordinateIndex → Derivation k K Ω} (hd : C.IsDualDerivationBasis d) (i : C.CoordinateIndex) (h : K) :
    ‖d i h‖₊ * C.expNegEps ≤ ‖(h : Ω)‖₊ := by
  classical
  by_cases h0 : (h : Ω) = 0
  · have : h = 0 := Subtype.ext h0
    subst this; simp
  obtain ⟨C', hle, hS⟩ := EventuallyOnCharts.exists_refinement_isAdaptedMonomial hE C {(h : Ω)} (by simp [h0])
  obtain ⟨d', hd'⟩ := (hD K C').1
  set e := indexEquiv C C'
  set A₀ := (jacobianMatrix C d' (coordInField C)).submatrix id e
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logScale (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, jacobianMatrix, of_apply, id]
    have := div_eq_sum_of_isDualDerivationBasis hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coord i) (d' (e j))
      (coordInField C' (e l)) (C'.logScale (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases hjl : j = l
    · subst hjl
      simp [logScale_ne_zero]
    · simp [hjl]
  have hJ : C.IsLogJacobian C' A₀.det := ⟨e, d', coordInField C, hd', fun _ => rfl, rfl⟩
  have heps : C.expNegEps ≤ ‖A₀.det‖₊ := expNegEps_le_valuation_of_isLogJacobian hle hJ
  have hA1 : ∀ a b, ‖A₀ᵀ a b‖₊ ≤ 1 := by
    intro a b
    have := apply_coordInField_div_logScale_mem hD C C' hle.ring_le hle.2 hd' b (e a)
    exact NormValuationBounds.normValuation_le_one_of_mem_ring C' _ this
  have hinv := nnnorm_inv_entry_mul_nnnorm_det_le_one A₀ᵀ B₀ hAB hA1
  rw [det_transpose] at hinv
  have hexp : d i h = ∑ l, B₀ i l * d' (e l) h := by
    rw [((hD K C').2 d' hd').2.2.2.2 (d i) (coordInField C') (fun _ => rfl) h]
    exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
  have hld : ∀ l, ‖d' l h‖₊ ≤ ‖(h : Ω)‖₊ := by
    intro l
    have hm := logDeriv_mem_ring_of_isMonomial hD C' hd' l h (hS _ (Finset.mem_singleton_self _)).1
    have h1 := NormValuationBounds.normValuation_le_one_of_mem_ring C' _ hm
    have h2 : ‖d' l h / (h : Ω)‖₊ ≤ 1 := h1
    rw [nnnorm_div, div_le_one (nnnorm_pos.2 h0)] at h2
    exact h2
  calc ‖d i h‖₊ * C.expNegEps ≤ ‖d i h‖₊ * ‖A₀.det‖₊ := mul_le_mul_of_nonneg_left heps bot_le
    _ = ‖∑ l, B₀ i l * d' (e l) h * A₀.det‖₊ := by rw [hexp, ← nnnorm_mul, Finset.sum_mul]
    _ ≤ ‖(h : Ω)‖₊ := by
      apply IsUltrametricDist.nnnorm_sum_le_of_forall_le
      intro l _
      rw [nnnorm_mul, nnnorm_mul, mul_right_comm]
      calc ‖B₀ i l‖₊ * ‖A₀.det‖₊ * ‖d' (e l) h‖₊ ≤ 1 * ‖(h : Ω)‖₊ :=
            mul_le_mul (hinv i l) (hld _) bot_le bot_le
        _ = ‖(h : Ω)‖₊ := one_mul _

end JacobianBound
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
