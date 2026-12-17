import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleValueSubring
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

theorem valuation_coeff_le_one_of_norm_evalAt_le_one (r : MvPolynomial (Fin n) K)
    (hr : ‖evalAt G.P₀ (constParams G.α₀ G.t₀) (rename Fin.castSucc r)‖ ≤ 1) (m) : v' (r.coeff m) ≤ 1 := by
  have h1 := G.g₀.2 (rename Fin.castSucc r) (Finsupp.mapDomain Fin.castSucc m)
  rw [coeff_rename_mapDomain _ (Fin.castSucc_injective n), G.hP] at h1
  rw [evalAt_eq_eval₂] at hr
  exact_mod_cast h1.trans hr

theorem evalAtBase_rename_eq_evalAt_map (r : MvPolynomial (Fin n) v'.integer) :
    G.evalAtBase (rename Fin.castSucc r) =
      evalAt G.P₀ (constParams G.α₀ G.t₀) (rename Fin.castSucc (map v'.integer.subtype r)) := by
  show eval₂ _ _ _ = _
  rw [eval₂_restrictPoint_eq_evalAt_map, map_rename]

theorem exists_mul_pullbackMulDenominator_sub_one_mem {U₀ : MvPolynomial (Fin n) v'.integer} (h : G.IsAdmissibleDenominator U₀)
    {g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {a}
    (hg : PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn G.γg v'.integer).map MvPolynomial.C) (residueIdealAway v' (rename Fin.castSucc U₀)) g a) (hw1 : ‖g (G.gaussPoint U₀)‖ = 1)
    (hw0 : (g (G.gaussPoint U₀)).coeff 0 ∈ residueBound G.P₀ G.α₀) : ∃ p, G.IsAdmissibleDenominator p ∧
      ∃ u, u * pullbackMulDenominator (rename Fin.castSucc p) a - 1 ∈ residueIdealAway v' (rename Fin.castSucc (U₀ * p)) := by
  set w := g (G.gaussPoint U₀) with hwdef
  have hwc : w.coeff 0 ≠ 0 := fun h0 => by
    have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one hw1.le).1 h0; rw [hw1] at this; exact lt_irrefl _ this
  obtain ⟨p, q, hpn, hqn, hp0, hpq⟩ := exists_mul_coeff_zero_eq (t₀ := G.t₀) G.norm_basePoint_eq_valuation hw0 hwc
  obtain ⟨pV, rfl⟩ := exists_map_subtype_eq_of_valuation_le_one p (G.valuation_coeff_le_one_of_norm_evalAt_le_one p hpn)
  obtain ⟨qV, rfl⟩ := exists_map_subtype_eq_of_valuation_le_one q (G.valuation_coeff_le_one_of_norm_evalAt_le_one q hqn)
  simp only [← G.evalAtBase_rename_eq_evalAt_map] at hpn hqn hp0 hpq
  set P := G.evalAtBase (rename Fin.castSucc pV) with hPdef
  set Qv := G.evalAtBase (rename Fin.castSucc qV) with hQdef
  have hP1 : ‖P‖ = 1 := norm_eq_one_of_coeff_zero_ne_zero hpn hp0
  have hP0 : P ≠ 0 := by intro e; rw [e, norm_zero] at hP1; exact zero_ne_one hP1
  have hpAdm : G.IsAdmissibleDenominator pV := hP1
  refine ⟨pV, hpAdm, rename some (rename Fin.castSucc qV) * (X none * rename some (rename Fin.castSucc U₀)), ?_⟩
  refine mem_residueIdealAway_of_norm_lt_one G.hP G.g₀ (G.isAdmissibleDenominator_mul h hpAdm) ?_
  have hcomp := pointAway_comp_pullbackMulDenominator (v' := v') (rename Fin.castSucc U₀) (rename Fin.castSucc pV) G.P₀
    (constParams G.α₀ G.t₀) (G.evalAtBase_ne_zero hpAdm)
  have hphi : pointAway v' (rename Fin.castSucc U₀ * rename Fin.castSucc pV) G.P₀ (constParams G.α₀ G.t₀)
      (pullbackMulDenominator (rename Fin.castSucc pV) a) = G.gaussPoint U₀ a := by
    rw [← RingHom.comp_apply, hcomp]
  have hU0 := G.evalAtBase_ne_zero h
  rw [map_mul (rename Fin.castSucc)]
  simp only [map_sub, map_mul, pointAway_rename, pointAway_X_none, map_one, hphi, eval₂_mul]
  have e1 : G.evalAtBase (rename Fin.castSucc qV) * ((G.evalAtBase (rename Fin.castSucc U₀) * P)⁻¹ *
      G.evalAtBase (rename Fin.castSucc U₀)) = Qv * P⁻¹ := by
    rw [mul_inv, mul_comm (G.evalAtBase (rename Fin.castSucc U₀))⁻¹, mul_assoc, inv_mul_cancel₀ hU0, mul_one]
  rw [e1]
  have hπa : ‖G.gaussPoint U₀ a‖ ≤ 1 := (G.isAdmissible_gaussPoint h).1 a
  have hwa : w.coeff 0 = (G.gaussPoint U₀ a).coeff 0 := Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_norm_sub_lt_one (PushedBall.IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hg _ (G.isAdmissible_gaussPoint h)).1
  have hPi : ‖P⁻¹‖ = 1 := by rw [norm_inv, hP1, inv_one]
  have hPc : (P⁻¹).coeff 0 * P.coeff 0 = 1 := by
    rw [← Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hPi.le hP1.le, inv_mul_cancel₀ hP0, coeff_zero_one]
  have hQP : ‖Qv * P⁻¹‖ ≤ 1 := by rw [norm_mul, hPi, mul_one]; exact hqn
  have hx : ‖Qv * P⁻¹ * G.gaussPoint U₀ a‖ ≤ 1 := by
    rw [norm_mul]; exact mul_le_one₀ hQP (norm_nonneg _) hπa
  refine Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq hx norm_one.le ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hQP hπa, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hqn hPi.le, coeff_zero_one, ← hwa]
  calc Qv.coeff 0 * (P⁻¹).coeff 0 * w.coeff 0 = (P⁻¹).coeff 0 * (w.coeff 0 * Qv.coeff 0) := by ring
    _ = 1 := by rw [hpq, hPc]

theorem inv_mem_admissibleValueSubring {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.admissibleValueSubring) (h1 : ‖x‖ = 1) (h0 : x.coeff 0 ∈ residueBound G.P₀ G.α₀) :
    x⁻¹ ∈ G.admissibleValueSubring := by
  obtain ⟨U₀, hU, g, ⟨a, hg⟩, rfl⟩ := hx
  obtain ⟨p, hp, u, hu⟩ := G.exists_mul_pullbackMulDenominator_sub_one_mem hU hg h1 h0
  have hm := isPresentedFunctionWithResidue_mul_denominator (rename Fin.castSucc U₀) (rename Fin.castSucc p) hg
  rw [← map_mul] at hm
  have hi := PushedBall.IsPresentedFunction.inv hm hu
  refine ⟨U₀ * p, G.isAdmissibleDenominator_mul hU hp, _, ⟨u, hi⟩, ?_⟩
  show (g (G.gaussPoint U₀))⁻¹ = (g ((pointAway v' (rename Fin.castSucc (U₀ * p)) G.P₀ (constParams G.α₀ G.t₀)).comp
    (pullbackMulDenominator (rename Fin.castSucc p))))⁻¹
  rw [map_mul (rename Fin.castSucc), pointAway_comp_pullbackMulDenominator _ _ _ _ (G.evalAtBase_ne_zero hp)]

end GaussPointContext

end Desingularization.LogResolution.AdditiveWords.HenselianValues
