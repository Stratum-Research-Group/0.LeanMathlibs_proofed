import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.JacobianDeterminantMonomial
open IntermediateField Matrix
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogJacobians

theorem logJacobianExistsAndMultiplicative_of_dualDerivationsExist {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hD : DualDerivationsExist k Ω w) (hM : MonomialProperties k Ω w) (hDiv : DivisorOfMonomialIsMonomial k Ω w) : LogJacobianExistsAndMultiplicative k Ω w := by
  intro K C C' hle
  refine ⟨exists_isLogJacobian hD C C', ?_⟩
  rintro J ⟨e, d', τ, hd', hτ, rfl⟩
  obtain rfl : τ = coordInField C := funext fun i => Subtype.ext (hτ i)
  rw [of_div_logScale_eq_jacobianMatrix_submatrix]
  obtain ⟨hmono, hmem⟩ := isMonomial_det_jacobianMatrix_and_mem hD hM hDiv C C' hle e hd'
  refine ⟨hmono, hmem, ?_, ?_⟩
  · rintro J' ⟨e₂, d₂, τ₂, hd₂, hτ₂, rfl⟩
    obtain rfl : τ₂ = coordInField C := funext fun i => Subtype.ext (hτ₂ i)
    obtain rfl : d₂ = d' := ((hD K C').2 d' hd').2.2.2.1 d₂ hd₂
    rw [of_div_logScale_eq_jacobianMatrix_submatrix]
    exact det_submatrix_eq_or_eq_neg _ (Equiv.refl _) e₂ (Equiv.refl _) e
  · rintro C'' J' J'' ⟨e', d'', τ', hd'', hτ', rfl⟩ ⟨e'', d''', τ'', hd''', hτ'', rfl⟩
    obtain rfl : τ'' = coordInField C := funext fun i => Subtype.ext (hτ'' i)
    obtain rfl : τ' = coordInField C' := funext fun i => Subtype.ext (hτ' i)
    obtain rfl : d''' = d'' := ((hD K C'').2 d'' hd'').2.2.2.1 d''' hd'''
    rw [of_div_logScale_eq_jacobianMatrix_submatrix, of_div_logScale_eq_jacobianMatrix_submatrix]
    have hc := det_submatrix_eq_mul_of_eq_sum_mul (jacobianMatrix C d''' (coordInField C)) (jacobianMatrix C d' (coordInField C)) (jacobianMatrix C' d''' (coordInField C'))
      (fun i m => div_eq_sum_of_isDualDerivationBasis hD C' hd' (fun j => rfl) (d''' m) (coordInField C i) (C.logScale i)) e e''
    rw [hc]
    rcases det_submatrix_eq_or_eq_neg (jacobianMatrix C' d''' (coordInField C')) e e'' (Equiv.refl _) e' with h | h <;> rw [h]
    · left; rfl
    · right; rw [mul_neg]; rfl

namespace LogJacobians
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

theorem expNegEps_le_valuation_of_isLogJacobian {C C' : ValuationChart w K} {J : Ω} (h : C.IsRefinedBy C') (hJ : C.IsLogJacobian C' J) : C.expNegEps ≤ w J :=
  csInf_le (OrderBot.bddBelow _) ⟨C', J, h, hJ, rfl⟩

theorem le_expNegEps_of_forall_le {C : ValuationChart w K} {a : ℝ≥0} (hne : ∃ C' J, C.IsRefinedBy C' ∧ C.IsLogJacobian C' J)
    (h : ∀ C' J, C.IsRefinedBy C' → C.IsLogJacobian C' J → a ≤ w J) : a ≤ C.expNegEps := by
  obtain ⟨C', J, h1, h2⟩ := hne
  refine le_csInf ⟨_, C', J, h1, h2, rfl⟩ ?_
  rintro b ⟨C'', J', h3, h4, rfl⟩
  exact h C'' J' h3 h4
end LogJacobians

theorem logJacobianMonomialMultiplicative_of_exists {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hJ : LogJacobianExistsAndMultiplicative k Ω w) (hO : LocalUniformizationOneRingDirected k Ω w) : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.LogJacobianMonomialMultiplicative k Ω w := by
  intro K hE C C' hle
  obtain ⟨J, hJJ⟩ := (hJ K C C' hle).1
  obtain ⟨hmono, hmem, -, hchain⟩ := (hJ K C C' hle).2 J hJJ
  refine ⟨J, hJJ, hmono, hmem, ?_⟩
  have hne' : ∃ C'' J, C'.IsRefinedBy C'' ∧ C'.IsLogJacobian C'' J := by
    obtain ⟨J₀, h₀⟩ := (hJ K C' C' (ValuationChart.IsRefinedBy.refl C')).1
    exact ⟨C', J₀, ValuationChart.IsRefinedBy.refl C', h₀⟩
  apply le_antisymm
  · rcases eq_or_ne (w J) 0 with h0 | h0
    · calc _ ≤ w J := expNegEps_le_valuation_of_isLogJacobian hle hJJ
        _ ≤ _ := by rw [h0, zero_mul]
    · have hpos : 0 < w J := pos_iff_ne_zero.2 h0
      have key : C.expNegEps / w J ≤ C'.expNegEps := by
        refine le_expNegEps_of_forall_le hne' ?_
        intro C'' J₁ hle1 hJ₁
        rw [div_le_iff₀ hpos]
        obtain ⟨J'', hJ''⟩ := (hJ K C C'' (hle.trans hle1)).1
        calc _ ≤ w J'' := expNegEps_le_valuation_of_isLogJacobian (hle.trans hle1) hJ''
          _ = w J * w J₁ := by rw [valuation_eq_of_eq_or_eq_neg w (hchain C'' J₁ J'' hJ₁ hJ''), map_mul]
          _ = _ := mul_comm _ _
      calc C.expNegEps = C.expNegEps / w J * w J := (div_mul_cancel₀ _ h0).symm
        _ ≤ C'.expNegEps * w J := mul_le_mul_of_nonneg_right key zero_le
        _ = _ := mul_comm _ _
  · refine le_expNegEps_of_forall_le ⟨C', J, hle, hJJ⟩ ?_
    intro Cx Jx hlex hJx
    obtain ⟨C3, h3x, h3'⟩ := (hO K).2 hE Cx C'
    obtain ⟨Jz, hJz⟩ := (hJ K C C3 (hlex.trans h3x)).1
    obtain ⟨Jy, hJy⟩ := (hJ K Cx C3 h3x).1
    obtain ⟨J₃, hJ₃⟩ := (hJ K C' C3 h3').1
    have hz1 := valuation_eq_of_eq_or_eq_neg w (((hJ K C Cx hlex).2 Jx hJx).2.2.2 C3 Jy Jz hJy hJz)
    have hz2 := valuation_eq_of_eq_or_eq_neg w (hchain C3 J₃ Jz hJ₃ hJz)
    have hy : w Jy ≤ 1 := C3.valuation_le_one ((hJ K Cx C3 h3x).2 Jy hJy).2.1
    calc w J * C'.expNegEps ≤ w J * w J₃ := mul_le_mul_of_nonneg_left (expNegEps_le_valuation_of_isLogJacobian h3' hJ₃) zero_le
      _ = w Jz := by rw [hz2, map_mul]
      _ = w Jx * w Jy := by rw [hz1, map_mul]
      _ ≤ w Jx * 1 := mul_le_mul_of_nonneg_left hy zero_le
      _ = w Jx := mul_one _

end Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts
