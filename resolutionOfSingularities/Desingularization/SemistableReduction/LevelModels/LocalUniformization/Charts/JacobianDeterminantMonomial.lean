import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.LogDerivative
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.MonomialDivisor
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem apply_coordInField_div_logScale_mem (hD : DualDerivationsExist k Ω w) {K : IntermediateField k Ω} (C C' : ValuationChart w K) (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {d' : C'.CoordinateIndex → Derivation k K Ω} (hd' : C'.IsDualDerivationBasis d') (i : C.CoordinateIndex)
    (j : C'.CoordinateIndex) : d' j (coordInField C i) / C.logScale i ∈ C'.R := by
  rcases i with i | i
  · exact logDeriv_mem_ring_of_isMonomial hD C' hd' j (coordInField C (Sum.inl i)) (hx i)
  · show _ / (1 : Ω) ∈ _
    rw [div_one]
    exact ((hD K C').2 d' hd').1 j _ (hR (C.coord_mem (Sum.inr i)))

theorem isMonomial_of_isMonomial_mul (hDiv : DivisorOfMonomialIsMonomial k Ω w) {K : IntermediateField k Ω} {C : ValuationChart w K} {f g : Ω} (hf : f ∈ C.R)
    (hg : g ∈ C.R) (h : C.IsMonomial (f * g)) : C.IsMonomial f :=
  hDiv K C f g hf hg h

theorem isMonomial_det_jacobianMatrix_and_mem (hD : DualDerivationsExist k Ω w) (hM : MonomialProperties k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) {K : IntermediateField k Ω}
    (C C' : ValuationChart w K) (hle : C.IsRefinedBy C') (e : C.CoordinateIndex ≃ C'.CoordinateIndex) {d' : C'.CoordinateIndex → Derivation k K Ω}
    (hd' : C'.IsDualDerivationBasis d') :
    C'.IsMonomial ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∧ ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R := by
  have hmem : ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R :=
    det_mem_subalgebra _ _ fun i j => apply_coordInField_div_logScale_mem hD C C' hle.ring_le hle.2 hd' i (e j)
  obtain ⟨d, hd⟩ := (hD K C).1
  have hD1 := ((hD K C).2 d hd).1
  set A₀ := (jacobianMatrix C d' (coordInField C)).submatrix id e
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logScale (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, jacobianMatrix, of_apply, id]
    have := div_eq_sum_of_isDualDerivationBasis hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coord i) (d' (e j))
      (coordInField C' (e l)) (C'.logScale (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [logScale_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hb : ∀ l : C'.CoordinateIndex, ∃ b ∈ C.R, C'.IsMonomial b ∧ C'.coord l * b ∈ C.R := fun l => hle.1.2 _ (C'.coord_mem l)
  choose b hbR hbM hbt using hb
  set β := ∏ l, (b (e l)) ^ 2 * C'.logScale (e l)
  have hβ : C'.IsMonomial β := ValuationChart.IsMonomial.prod _ fun l _ => ((hbM _).pow 2).mul (isMonomial_logScale C' _)
  have hg : β * B₀.det ∈ C'.R := by
    rw [← det_mul_row]
    apply det_mem_subalgebra
    intro i l
    simp only [of_apply, B₀]
    set bK : K := ⟨b (e l), C.mem_field_of_mem_ring (hbR _)⟩
    have key := sq_mul_apply_eq_sub (d i) (coordInField C' (e l)) bK
    have h1 : (b (e l)) ^ 2 * C'.logScale (e l) * (d i (coordInField C' (e l)) / C'.logScale (e l)) =
        (bK : Ω) ^ 2 * d i (coordInField C' (e l)) := by
      have := logScale_ne_zero C' (e l)
      field_simp
      ring
    rw [h1, key]
    apply hle.ring_le
    exact sub_mem (mul_mem (hD1 i _ (hbt _)) (hbR _)) (mul_mem (hbt _) (hD1 i _ (hbR _)))
  have hJm : C'.IsMonomial (A₀.det * (β * B₀.det)) := by rw [mul_left_comm, hdet, mul_one]; exact hβ
  exact ⟨isMonomial_of_isMonomial_mul hDiv hmem hg hJm, hmem⟩

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians
