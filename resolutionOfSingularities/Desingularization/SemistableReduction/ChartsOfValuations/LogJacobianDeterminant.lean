import Desingularization.SemistableReduction.ChartsOfValuations.LogDerivative
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts.LogJacobian
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem dualDerivation_coord_div_mem_localRing (hD : DualDerivationsExistUnique k Ω w) {K : IntermediateField k Ω} (C C' : MonomialChart w K) (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {d' : C'.CoordinateIndex → Derivation k K Ω} (hd' : C'.IsDualDerivationBasis d') (i : C.CoordinateIndex)
    (j : C'.CoordinateIndex) : d' j (coordInField C i) / C.logNormalizer i ∈ C'.R := by
  rcases i with i | i
  · exact logDeriv_mem_localRing_of_isMonomial hD C' hd' j (coordInField C (Sum.inl i)) (hx i)
  · show _ / (1 : Ω) ∈ _
    rw [div_one]
    exact ((hD K C').2 d' hd').1 j _ (hR (C.coordinates_mem (Sum.inr i)))

theorem isMonomial_det_and_det_mem_localRing (hD : DualDerivationsExistUnique k Ω w) (hM : ChartMonomialProperties k Ω w) {K : IntermediateField k Ω}
    (C C' : MonomialChart w K) (hle : C.IsDominatedBy C') (e : C.CoordinateIndex ≃ C'.CoordinateIndex) {d' : C'.CoordinateIndex → Derivation k K Ω}
    (hd' : C'.IsDualDerivationBasis d') :
    C'.IsMonomial ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∧ ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R := by
  have hmem : ((jacobianMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R :=
    det_mem_of_forall_mem _ _ fun i j => dualDerivation_coord_div_mem_localRing hD C C' hle.localRing_le hle.2 hd' i (e j)
  obtain ⟨d, hd⟩ := (hD K C).1
  have hD1 := ((hD K C).2 d hd).1
  set A₀ := (jacobianMatrix C d' (coordInField C)).submatrix id e
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logNormalizer (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, jacobianMatrix, of_apply, id]
    have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coordinates i) (d' (e j))
      (coordInField C' (e l)) (C'.logNormalizer (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [logNormalizer_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hb : ∀ l : C'.CoordinateIndex, ∃ b ∈ C.R, C'.IsMonomial b ∧ C'.coordinates l * b ∈ C.R := fun l => hle.1.2 _ (C'.coordinates_mem l)
  choose b hbR hbM hbt using hb
  set β := ∏ l, (b (e l)) ^ 2 * C'.logNormalizer (e l)
  have hβ : C'.IsMonomial β := MonomialChart.IsMonomial.prod _ fun l _ => ((hbM _).pow 2).mul (isMonomial_logNormalizer C' _)
  have hg : β * B₀.det ∈ C'.R := by
    rw [← det_mul_row]
    apply det_mem_of_forall_mem
    intro i l
    simp only [of_apply, B₀]
    set bK : K := ⟨b (e l), C.mem_field_of_mem_localRing (hbR _)⟩
    have key := sq_mul_derivation_eq_sub (d i) (coordInField C' (e l)) bK
    have h1 : (b (e l)) ^ 2 * C'.logNormalizer (e l) * (d i (coordInField C' (e l)) / C'.logNormalizer (e l)) =
        (bK : Ω) ^ 2 * d i (coordInField C' (e l)) := by
      have := logNormalizer_ne_zero C' (e l)
      field_simp
      ring
    rw [h1, key]
    apply hle.localRing_le
    exact sub_mem (mul_mem (hD1 i _ (hbt _)) (hbR _)) (mul_mem (hbt _) (hD1 i _ (hbR _)))
  have hJm : C'.IsMonomial (A₀.det * (β * B₀.det)) := by rw [mul_left_comm, hdet, mul_one]; exact hβ
  exact ⟨(hM K C').2.1 _ hmem _ hg hJm, hmem⟩

end Desingularization.SemistableReduction.Charts.LogJacobian
