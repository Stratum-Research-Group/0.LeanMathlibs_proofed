import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LogDerivativeMatrix
open IntermediateField Matrix
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian
open Desingularization.LogResolution.ThickLocalUniformization

open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem derivMatrix_entry_mem_centerRing (hD : ExistsUniqueDualDerivations k Ω w) {K : IntermediateField k Ω} (C C' : ValuationChart w K) (hR : C.R ≤ C'.R)
    (hx : ∀ i, C'.IsMonomial (C.x i)) {d' : C'.CoordinateIndex → Derivation k K Ω} (hd' : C'.IsDualDerivations d') (i : C.CoordinateIndex)
    (j : C'.CoordinateIndex) : d' j (coordInField C i) / C.logNormalizer i ∈ C'.R := by
  rcases i with i | i
  · exact logDeriv_mem_centerRing_of_isMonomial hD C' hd' j (coordInField C (Sum.inl i)) (hx i)
  · show _ / (1 : Ω) ∈ _
    rw [div_one]
    exact ((hD K C').2 d' hd').1 j _ (hR (C.coords_mem (Sum.inr i)))

theorem isMonomial_and_mem_centerRing_det_derivMatrix (hD : ExistsUniqueDualDerivations k Ω w) (hM : MonomialProperties k Ω w) {K : IntermediateField k Ω}
    (C C' : ValuationChart w K) (hle : C.IsDominatedBy C') (e : C.CoordinateIndex ≃ C'.CoordinateIndex) {d' : C'.CoordinateIndex → Derivation k K Ω}
    (hd' : C'.IsDualDerivations d') :
    C'.IsMonomial ((derivMatrix C d' (coordInField C)).submatrix id e).det ∧ ((derivMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R := by
  have hmem : ((derivMatrix C d' (coordInField C)).submatrix id e).det ∈ C'.R :=
    det_mem_subalgebra _ _ fun i j => derivMatrix_entry_mem_centerRing hD C C' hle.centerRing_le hle.2 hd' i (e j)
  obtain ⟨d, hd⟩ := (hD K C).1
  have hD1 := ((hD K C).2 d hd).1
  set A₀ := (derivMatrix C d' (coordInField C)).submatrix id e
  set B₀ : Matrix C.CoordinateIndex C.CoordinateIndex Ω := of fun i l => d i (coordInField C' (e l)) / C'.logNormalizer (e l)
  have hAB : A₀ᵀ * B₀ = 1 := by
    ext j l
    simp only [Matrix.mul_apply, transpose_apply, A₀, B₀, submatrix_apply, derivMatrix, of_apply, id]
    have := derivation_div_eq_sum_dual_mul hD C hd (fun i => rfl : ∀ i, ((coordInField C i : K) : Ω) = C.coords i) (d' (e j))
      (coordInField C' (e l)) (C'.logNormalizer (e l))
    rw [Finset.sum_congr rfl fun i _ => mul_comm _ _, ← this, hd' (e j) (e l) _ rfl, Matrix.one_apply]
    by_cases h : j = l
    · subst h
      simp [logNormalizer_ne_zero]
    · simp [h]
  have hdet : A₀.det * B₀.det = 1 := by rw [← det_transpose A₀, ← det_mul, hAB, det_one]
  have hb : ∀ l : C'.CoordinateIndex, ∃ b ∈ C.R, C'.IsMonomial b ∧ C'.coords l * b ∈ C.R := fun l => hle.1.2 _ (C'.coords_mem l)
  choose b hbR hbM hbt using hb
  set β := ∏ l, (b (e l)) ^ 2 * C'.logNormalizer (e l)
  have hβ : C'.IsMonomial β := ValuationChart.IsMonomial.prod _ fun l _ => ((hbM _).pow 2).mul (isMonomial_logNormalizer C' _)
  have hg : β * B₀.det ∈ C'.R := by
    rw [← det_mul_row]
    apply det_mem_subalgebra
    intro i l
    simp only [of_apply, B₀]
    set bK : K := ⟨b (e l), C.mem_of_mem_centerRing (hbR _)⟩
    have key := sq_mul_derivation_eq_sub (d i) (coordInField C' (e l)) bK
    have h1 : (b (e l)) ^ 2 * C'.logNormalizer (e l) * (d i (coordInField C' (e l)) / C'.logNormalizer (e l)) =
        (bK : Ω) ^ 2 * d i (coordInField C' (e l)) := by
      have := logNormalizer_ne_zero C' (e l)
      field_simp
      ring
    rw [h1, key]
    apply hle.centerRing_le
    exact sub_mem (mul_mem (hD1 i _ (hbt _)) (hbR _)) (mul_mem (hbt _) (hD1 i _ (hbR _)))
  have hJm : C'.IsMonomial (A₀.det * (β * B₀.det)) := by rw [mul_left_comm, hdet, mul_one]; exact hβ
  exact ⟨(hM K C').2.1 _ hmem _ hg hJm, hmem⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.LogJacobian

theorem logJacUniqueMultiplicative_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hD : ExistsUniqueDualDerivations k Ω w) (hM : MonomialProperties k Ω w) : LogJacUniqueMultiplicative k Ω w := by
  obtain rfl := eq_ringExpChar_of_charP (Ω := Ω) p
  intro K C C' hle
  refine ⟨exists_isLogJacobian hD C C', ?_⟩
  rintro J ⟨e, d', τ, hd', hτ, rfl⟩
  obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  rw [of_div_logNormalizer_eq_submatrix_derivMatrix]
  obtain ⟨hmono, hmem⟩ := isMonomial_and_mem_centerRing_det_derivMatrix hD hM C C' hle e hd'
  refine ⟨hmono, hmem, ?_, ?_⟩
  · rintro J' ⟨e₂, d₂, τ₂, hd₂, hτ₂, rfl⟩
    obtain rfl : τ₂ = coordInField C := funext fun i => Subtype.ext (hτ₂ i)
    obtain rfl : d₂ = d' := ((hD K C').2 d' hd').2.2.2.1 d₂ hd₂
    rw [of_div_logNormalizer_eq_submatrix_derivMatrix]
    exact det_submatrix_eq_or_eq_neg _ (Equiv.refl _) e₂ (Equiv.refl _) e
  · rintro C'' J' J'' ⟨e', d'', τ', hd'', hτ', rfl⟩ ⟨e'', d''', τ'', hd''', hτ'', rfl⟩
    obtain rfl : τ'' = coordInField C := funext fun i => Subtype.ext (hτ'' i)
    obtain rfl : τ' = coordInField C' := funext fun i => Subtype.ext (hτ' i)
    obtain rfl : d''' = d'' := ((hD K C'').2 d'' hd'').2.2.2.1 d''' hd'''
    rw [of_div_logNormalizer_eq_submatrix_derivMatrix, of_div_logNormalizer_eq_submatrix_derivMatrix]
    have hc := det_submatrix_eq_mul_of_entry_eq_sum (derivMatrix C d''' (coordInField C)) (derivMatrix C d' (coordInField C)) (derivMatrix C' d''' (coordInField C'))
      (fun i m => derivation_div_eq_sum_dual_mul hD C' hd' (fun j => rfl) (d''' m) (coordInField C i) (C.logNormalizer i)) e e''
    rw [hc]
    rcases det_submatrix_eq_or_eq_neg (derivMatrix C' d''' (coordInField C')) e e'' (Equiv.refl _) e' with h | h <;> rw [h]
    · left; rfl
    · right; rw [mul_neg]; rfl

namespace LogJacobian
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem infLogJacobianNorm_le_of_isLogJacobian {C C' : ValuationChart w K} {J : Ω} (h : C.IsDominatedBy C') (hJ : C.IsLogJacobian C' J) : C.infLogJacobianNorm ≤ w J :=
  csInf_le (OrderBot.bddBelow _) ⟨C', J, h, hJ, rfl⟩

theorem le_infLogJacobianNorm {C : ValuationChart w K} {a : ℝ≥0} (hne : ∃ C' J, C.IsDominatedBy C' ∧ C.IsLogJacobian C' J)
    (h : ∀ C' J, C.IsDominatedBy C' → C.IsLogJacobian C' J → a ≤ w J) : a ≤ C.infLogJacobianNorm := by
  obtain ⟨C', J, h1, h2⟩ := hne
  refine le_csInf ⟨_, C', J, h1, h2, rfl⟩ ?_
  rintro b ⟨C'', J', h3, h4, rfl⟩
  exact h C'' J' h3 h4
end LogJacobian

theorem existsMonomialLogJac_of_logJacUniqueMultiplicative {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
        (hJ : LogJacUniqueMultiplicative k Ω w) (hO : LocalUniformizationIffMonomialCharts k Ω w) (hG : ChartGroundedOfDenOverOrLE k Ω w) : ExistsMonomialLogJac k Ω w := by
  intro κ K hE C C' hCG hle
  obtain ⟨J, hJJ⟩ := (hJ K C C' hle).1
  obtain ⟨hmono, hmem, -, hchain⟩ := (hJ K C C' hle).2 J hJJ
  refine ⟨J, hJJ, hmono, hmem, ?_⟩
  have hne' : ∃ C'' J, C'.IsDominatedBy C'' ∧ C'.IsLogJacobian C'' J := by
    obtain ⟨J₀, h₀⟩ := (hJ K C' C' (ValuationChart.IsDominatedBy.refl C')).1
    exact ⟨C', J₀, ValuationChart.IsDominatedBy.refl C', h₀⟩
  apply le_antisymm
  · rcases eq_or_ne (w J) 0 with h0 | h0
    · calc _ ≤ w J := infLogJacobianNorm_le_of_isLogJacobian hle hJJ
        _ ≤ _ := by rw [h0, zero_mul]
    · have hpos : 0 < w J := pos_iff_ne_zero.2 h0
      have key : C.infLogJacobianNorm / w J ≤ C'.infLogJacobianNorm := by
        refine le_infLogJacobianNorm hne' ?_
        intro C'' J₁ hle1 hJ₁
        rw [div_le_iff₀ hpos]
        obtain ⟨J'', hJ''⟩ := (hJ K C C'' (hle.trans hle1)).1
        calc _ ≤ w J'' := infLogJacobianNorm_le_of_isLogJacobian (hle.trans hle1) hJ''
          _ = w J * w J₁ := by rw [valuation_eq_of_eq_or_eq_neg w (hchain C'' J₁ J'' hJ₁ hJ''), map_mul]
          _ = _ := mul_comm _ _
      calc C.infLogJacobianNorm = C.infLogJacobianNorm / w J * w J := (div_mul_cancel₀ _ h0).symm
        _ ≤ C'.infLogJacobianNorm * w J := mul_le_mul_of_nonneg_right key zero_le
        _ = _ := mul_comm _ _
  · refine le_infLogJacobianNorm ⟨C', J, hle, hJJ⟩ ?_
    intro Cx Jx hlex hJx
    obtain ⟨C3, -, h3x, h3'⟩ := (hO κ K).2 hE Cx C' ((hG κ K Cx).2 C hCG hlex) ((hG κ K C').2 C hCG hle)
    obtain ⟨Jz, hJz⟩ := (hJ K C C3 (hlex.trans h3x)).1
    obtain ⟨Jy, hJy⟩ := (hJ K Cx C3 h3x).1
    obtain ⟨J₃, hJ₃⟩ := (hJ K C' C3 h3').1
    have hz1 := valuation_eq_of_eq_or_eq_neg w (((hJ K C Cx hlex).2 Jx hJx).2.2.2 C3 Jy Jz hJy hJz)
    have hz2 := valuation_eq_of_eq_or_eq_neg w (hchain C3 J₃ Jz hJ₃ hJz)
    have hy : w Jy ≤ 1 := C3.valuation_le_one ((hJ K Cx C3 h3x).2 Jy hJy).2.1
    calc w J * C'.infLogJacobianNorm ≤ w J * w J₃ := mul_le_mul_of_nonneg_left (infLogJacobianNorm_le_of_isLogJacobian h3' hJ₃) zero_le
      _ = w Jz := by rw [hz2, map_mul]
      _ = w Jx * w Jy := by rw [hz1, map_mul]
      _ ≤ w Jx * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ = w Jx := mul_one _

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
