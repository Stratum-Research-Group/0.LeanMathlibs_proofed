import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.ValuationRingToField
open Polynomial IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.GaussPointFamily

universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isHenselianFunctionWithResidue_of_mem_henselization [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω))
    (L : IntermediateField k Ω) (e : ℕ) {y f : Ω} (hy : y ∈ henselization (normValuation Ω) L) (hf : f ∈ L)
    (hx1 : ‖y / f‖ = 1) :
    ∃ c : (restrictValuation (normValuation Ω) L).integer, restrictValuation (normValuation Ω) L (c : L) = 1 ∧
      ∃ g : (MvPolynomial (Fin e) (restrictValuation (normValuation Ω) L).integer →+* Ω) → Ω,
      IsHenselianFunctionWithResidue (extendedMaximalIdeal (restrictValuation (normValuation Ω) L) (restrictValuation (normValuation Ω) L).integer e) g (MvPolynomial.C c) ∧
      ∀ P : L →ₐ[k] Ω, IsIsometricPoint (restrictValuation (normValuation Ω) L) P → ∀ s : Fin e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        ∀ j : Ω →ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → (∀ z : L, j z = P z) →
          g (evalPoint (restrictPoint P (restrictValuation (normValuation Ω) L).integer) s) = j (y / f) := by
  classical
  obtain ⟨A, G, θ₀, θ, -, hAF, hA1, ⟨-, hGA, hθ₀A, hGθ, hG', hθθ₀⟩, hθh, hEqMinpolyMap, hxs⟩ :=
    HenselianValuations.HenselizationAndKrasner.henselizationGeneratedByHenselRoot hw L {y} (by simpa using hy)
  have hyF : y ∈ L ⊔ adjoin k {θ} := hxs y (by simp)
  have hxF : y / f ∈ L ⊔ adjoin k {θ} :=
    div_mem hyF ((le_sup_left : L ≤ L ⊔ adjoin k {θ}) hf)
  have hA1' : ∀ z ∈ A, ‖z‖ ≤ 1 := fun z hz => by
    have := hA1 z hz
    change ‖z‖₊ ≤ 1 at this
    exact_mod_cast this
  have hGi : CoeffsNormLeOne G := fun i => hA1' _ (hGA i)
  have hθ₀F : θ₀ ∈ L := hAF hθ₀A
  have hθ₀1 : ‖θ₀‖ ≤ 1 := hA1' _ hθ₀A
  have hG'1 : ‖(derivative G).eval θ‖ = 1 := by
    change ‖(derivative G).eval θ‖₊ = 1 at hG'
    rw [← coe_nnnorm, hG']; simp
  have hθθ₀' : ‖θ - θ₀‖ < 1 := by
    change ‖θ - θ₀‖₊ < 1 at hθθ₀
    exact_mod_cast hθθ₀
  obtain ⟨P₁, P₂, hP₁F, hP₁i, hP₂F, hP₂i, hP₂θ, hxe⟩ :=
    exists_eq_eval_div_eval_of_mem_adjoin L hEqMinpolyMap hθh.1 hGi hθ₀F hθ₀1 hθθ₀' hG'1 hxF hx1.le
  have hθ1 : ‖θ‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (θ - θ₀) θ₀
    rw [sub_add_cancel] at this
    exact this.trans (max_le hθθ₀'.le hθ₀1)
  obtain ⟨GV, hGV⟩ := exists_map_valuationRingToField_eq L G (fun i => hAF (hGA i)) hGi
  obtain ⟨P₁V, hP₁V⟩ := exists_map_valuationRingToField_eq L P₁ hP₁F hP₁i
  obtain ⟨P₂V, hP₂V⟩ := exists_map_valuationRingToField_eq L P₂ hP₂F hP₂i
  let θ₀V : (restrictValuation (normValuation Ω) L).integer := ⟨⟨θ₀, hθ₀F⟩, by change ‖θ₀‖₊ ≤ 1; exact_mod_cast hθ₀1⟩
  have hφθ₀ : valuationRingToField L θ₀V = θ₀ := rfl
  have near : ∀ q : Polynomial Ω, CoeffsNormLeOne q → ‖q.eval θ₀ - q.eval θ‖ < 1 := fun q hq =>
    (norm_eval_sub_eval_le hq hθ₀1 hθ1).trans_lt (by rw [← norm_neg, neg_sub]; exact hθθ₀')
  have hGθ₀ : ‖G.eval θ₀‖ < 1 := by simpa [hGθ] using near G hGi
  have hG'θ₀ : ‖(derivative G).eval θ₀‖ = 1 := by
    rw [← hG'1]
    exact LetterComposition.norm_eq_of_norm_sub_lt (by rw [hG'1]; exact near _ (coeffsNormLeOne_derivative hGi))
  have hP₂θ₀ : ‖P₂.eval θ₀‖ = 1 := by
    rw [← hP₂θ]; exact LetterComposition.norm_eq_of_norm_sub_lt (by rw [hP₂θ]; exact near _ hP₂i)
  have hP₂0 : P₂.eval θ ≠ 0 := by
    intro h; rw [h, norm_zero] at hP₂θ; exact zero_ne_one hP₂θ
  have hP₁θ : ‖P₁.eval θ‖ = 1 := by
    have : P₁.eval θ = y / f * P₂.eval θ := by rw [hxe, div_mul_cancel₀ _ hP₂0]
    rw [this, norm_mul, hx1, hP₂θ, one_mul]
  have hP₁θ₀ : ‖P₁.eval θ₀‖ = 1 := by
    rw [← hP₁θ]; exact LetterComposition.norm_eq_of_norm_sub_lt (by rw [hP₁θ]; exact near _ hP₁i)
  have h1 : restrictValuation (normValuation Ω) L ((GV.eval θ₀V : (restrictValuation (normValuation Ω) L).integer) : L) < 1 := by
    change ‖valuationRingToField L (GV.eval θ₀V)‖₊ < 1
    rw [valuationRingToField_eval L hGV, hφθ₀]; exact_mod_cast hGθ₀
  have h2 : restrictValuation (normValuation Ω) L (((derivative GV).eval θ₀V : (restrictValuation (normValuation Ω) L).integer) : L) = 1 := by
    change ‖valuationRingToField L ((derivative GV).eval θ₀V)‖₊ = 1
    rw [valuationRingToField_eval L (q := derivative G) (by rw [← Polynomial.derivative_map, hGV]), hφθ₀]
    exact NNReal.eq (by simpa using hG'θ₀)
  have h3 : restrictValuation (normValuation Ω) L ((P₂V.eval θ₀V : (restrictValuation (normValuation Ω) L).integer) : L) = 1 := by
    change ‖valuationRingToField L (P₂V.eval θ₀V)‖₊ = 1
    rw [valuationRingToField_eval L hP₂V, hφθ₀]
    exact NNReal.eq (by simpa using hP₂θ₀)
  obtain ⟨c, hc, g, hg, hval⟩ :=
    ExtendedAction.exists_isHenselianFunctionWithResidue_div_at_root (k := k) (F := Ω) (e := e) GV P₁V P₂V θ₀V h1 h2 h3
  refine ⟨c, ?_, g, hg, fun P hP s hs j hj hjP => ?_⟩
  · have e1 := congrArg (valuationRingToField L) hc
    rw [map_mul, valuationRingToField_eval L hP₂V, valuationRingToField_eval L hP₁V, hφθ₀] at e1
    have hc1 : ‖valuationRingToField L c‖ = 1 := by
      have := congrArg norm e1
      rwa [norm_mul, hP₂θ₀, hP₁θ₀, mul_one] at this
    change ‖valuationRingToField L c‖₊ = 1
    exact NNReal.eq (by simpa using hc1)
  have ht1 : Polynomial.eval₂ (restrictPoint P (restrictValuation (normValuation Ω) L).integer) (j θ) GV = 0 := by
    rw [eval₂_restrictPoint_eq_map_eval L hGV j P hjP, hGθ, map_zero]
  have ht2 : ‖j θ - P (θ₀V : L)‖ < 1 := by
    rw [← hjP, ← map_sub, hj]; exact hθθ₀'
  rw [hval P hP s hs _ ht1 ht2, eval₂_restrictPoint_eq_map_eval L hP₁V j P hjP, eval₂_restrictPoint_eq_map_eval L hP₂V j P hjP,
    ← map_div₀, hxe]

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ExtendedAction
