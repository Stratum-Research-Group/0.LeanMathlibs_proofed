import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AdmissibleSubring
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

theorem valuation_coeff_le_one_of_norm_evalAt_le_one (r : MvPolynomial (Fin n) K)
    (hr : ‖evalAt G.P₀ (paramsOfConst G.α₀ G.t₀) (rename Fin.castSucc r)‖ ≤ 1) (m) : v' (r.coeff m) ≤ 1 := by
  have h1 := G.g₀.2 (rename Fin.castSucc r) (Finsupp.mapDomain Fin.castSucc m)
  rw [coeff_rename_mapDomain _ (Fin.castSucc_injective n), G.hP] at h1
  rw [evalAt_apply] at hr
  exact_mod_cast h1.trans hr

theorem evalAtBasePoint_rename_eq_evalAt (r : MvPolynomial (Fin n) v'.integer) :
    G.evalAtBasePoint (rename Fin.castSucc r) =
      evalAt G.P₀ (paramsOfConst G.α₀ G.t₀) (rename Fin.castSucc (map v'.integer.subtype r)) := by
  show eval₂ _ _ _ = _
  rw [eval₂_restrictPoint_eq_evalAt, map_rename]

theorem exists_mul_sub_one_mem_denominatorIdeal {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* RealHahnSeriesField κ) → RealHahnSeriesField κ} {a}
    (hg : ValuationAtlases.IsHenselianFunctionWithResidue (denominatorIdeal v' (rename Fin.castSucc U₀)) g a) (hw1 : ‖g (G.gaussPointWithInverse U₀)‖ = 1)
    (hw0 : (g (G.gaussPointWithInverse U₀)).coeff 0 ∈ residueFieldAdjoin G.P₀ G.α₀) : ∃ p, G.IsAdmissibleDenominator p ∧
      ∃ u, u * mulDenominatorPullback (rename Fin.castSucc p) a - 1 ∈ denominatorIdeal v' (rename Fin.castSucc (U₀ * p)) := by
  set w := g (G.gaussPointWithInverse U₀) with hwdef
  have hwc : w.coeff 0 ≠ 0 := fun h0 => by
    have := (coeff_zero_eq_zero_iff hw1.le).1 h0; rw [hw1] at this; exact lt_irrefl _ this
  obtain ⟨p, q, hpn, hqn, hp0, hpq⟩ := exists_mul_coeff_zero_evalAt_eq (t₀ := G.t₀) G.norm_basePoint_apply_eq_valuation hw0 hwc
  obtain ⟨pV, rfl⟩ := exists_map_integer_eq_of_valuation_coeff_le_one p (G.valuation_coeff_le_one_of_norm_evalAt_le_one p hpn)
  obtain ⟨qV, rfl⟩ := exists_map_integer_eq_of_valuation_coeff_le_one q (G.valuation_coeff_le_one_of_norm_evalAt_le_one q hqn)
  simp only [← G.evalAtBasePoint_rename_eq_evalAt] at hpn hqn hp0 hpq
  set P := G.evalAtBasePoint (rename Fin.castSucc pV) with hPdef
  set Qv := G.evalAtBasePoint (rename Fin.castSucc qV) with hQdef
  have hP1 : ‖P‖ = 1 := norm_eq_one_of_le_one_of_coeff_zero_ne_zero hpn hp0
  have hP0 : P ≠ 0 := by intro e; rw [e, norm_zero] at hP1; exact zero_ne_one hP1
  have hpAdm : G.IsAdmissibleDenominator pV := hP1
  refine ⟨pV, hpAdm, rename some (rename Fin.castSucc qV) * (X none * rename some (rename Fin.castSucc U₀)), ?_⟩
  refine mem_denominatorIdeal_of_norm_lt_one G.hP G.g₀ (G.isAdmissibleDenominator_mul h hpAdm) ?_
  have hcomp := pointWithInverse_mul_comp_mulDenominatorPullback (v' := v') (rename Fin.castSucc U₀) (rename Fin.castSucc pV) G.P₀
    (paramsOfConst G.α₀ G.t₀) (G.evalAtBasePoint_ne_zero_of_isAdmissibleDenominator hpAdm)
  have hphi : pointWithInverse v' (rename Fin.castSucc U₀ * rename Fin.castSucc pV) G.P₀ (paramsOfConst G.α₀ G.t₀)
      (mulDenominatorPullback (rename Fin.castSucc pV) a) = G.gaussPointWithInverse U₀ a := by
    rw [← RingHom.comp_apply, hcomp]
  have hU0 := G.evalAtBasePoint_ne_zero_of_isAdmissibleDenominator h
  rw [map_mul (rename Fin.castSucc)]
  simp only [map_sub, map_mul, pointWithInverse_rename_some, pointWithInverse_X_none, map_one, hphi, eval₂_mul]
  have e1 : G.evalAtBasePoint (rename Fin.castSucc qV) * ((G.evalAtBasePoint (rename Fin.castSucc U₀) * P)⁻¹ *
      G.evalAtBasePoint (rename Fin.castSucc U₀)) = Qv * P⁻¹ := by
    rw [mul_inv, mul_comm (G.evalAtBasePoint (rename Fin.castSucc U₀))⁻¹, mul_assoc, inv_mul_cancel₀ hU0, mul_one]
  rw [e1]
  have hπa : ‖G.gaussPointWithInverse U₀ a‖ ≤ 1 := (G.isAdmissiblePoint_gaussPointWithInverse h).1 a
  have hwa : w.coeff 0 = (G.gaussPointWithInverse U₀ a).coeff 0 := coeff_zero_eq_of_norm_sub_lt_one (ValuationAtlases.IsHenselianFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissiblePoint_gaussPointWithInverse h)).1
  have hPi : ‖P⁻¹‖ = 1 := by rw [norm_inv, hP1, inv_one]
  have hPc : (P⁻¹).coeff 0 * P.coeff 0 = 1 := by
    rw [← coeff_zero_mul hPi.le hP1.le, inv_mul_cancel₀ hP0, coeff_one_zero]
  have hQP : ‖Qv * P⁻¹‖ ≤ 1 := by rw [norm_mul, hPi, mul_one]; exact hqn
  have hx : ‖Qv * P⁻¹ * G.gaussPointWithInverse U₀ a‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hQP (norm_nonneg _) hπa
  refine norm_sub_lt_one_of_coeff_zero_eq hx norm_one.le ?_
  rw [coeff_zero_mul hQP hπa, coeff_zero_mul hqn hPi.le, coeff_one_zero, ← hwa]
  calc Qv.coeff 0 * (P⁻¹).coeff 0 * w.coeff 0 = (P⁻¹).coeff 0 * (w.coeff 0 * Qv.coeff 0) := by ring
    _ = 1 := by rw [hpq, hPc]

theorem inv_mem_admissibleSubring {x : RealHahnSeriesField κ} (hx : x ∈ G.admissibleSubring) (h1 : ‖x‖ = 1) (h0 : x.coeff 0 ∈ residueFieldAdjoin G.P₀ G.α₀) :
    x⁻¹ ∈ G.admissibleSubring := by
  obtain ⟨U₀, hU, g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨p, hp, u, hu⟩ := G.exists_mul_sub_one_mem_denominatorIdeal hU hg h1 h0
  have hm := isHenselianFunctionWithResidue_mul_denominator (rename Fin.castSucc U₀) (rename Fin.castSucc p) hg
  rw [← map_mul] at hm
  have hi := ValuationAtlases.IsHenselianFunction.isHenselianFunctionWithResidue_inv hm hu
  refine ⟨U₀ * p, G.isAdmissibleDenominator_mul hU hp, _, ⟨u, hi⟩, ?_⟩
  show (g (G.gaussPointWithInverse U₀))⁻¹ = (g ((pointWithInverse v' (rename Fin.castSucc (U₀ * p)) G.P₀ (paramsOfConst G.α₀ G.t₀)).comp
    (mulDenominatorPullback (rename Fin.castSucc p))))⁻¹
  rw [map_mul (rename Fin.castSucc), pointWithInverse_mul_comp_mulDenominatorPullback _ _ _ _ (G.evalAtBasePoint_ne_zero_of_isAdmissibleDenominator hp)]

end GaussPointContext

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
