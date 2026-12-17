import Desingularization.LogResolution.ThickLocalUniformization.GradedTrivialAutomorphism
open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

def withEndPoint (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b) : LetterSetup.GaussBase k κ v U :=
  { B with W₀ := W, sg := sg, frac := frac }

theorem pointOf_congr (B : LetterSetup.GaussBase k κ v U) {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q₁ = Q₂)
    (hc : c₁ = c₂) (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) : B.pointOf h₁ = B.pointOf h₂ := by
  subst hQ hc
  rfl

theorem ne_zero_of_gaussBase (B : LetterSetup.GaussBase k κ v U) : U ≠ 0 := by
  intro h
  have h1 : evalAt B.P₀ B.c₀ U = 0 := by
    have key : ∀ V : MvPolynomial (Fin N) K, V = 0 → evalAt B.P₀ B.c₀ V = 0 := fun V hV => by
      rw [hV, map_zero]
    exact key U h
  exact B.adm.evalAt_ne_zero h1

theorem endPoint_mem_closureSubring (B : LetterSetup.GaussBase k κ v U) (z : K) : B.W₀ z ∈ B.closureSubring := by
  have hinv : ∀ b, B.W₀ b ∈ B.closureSubring → B.W₀ b⁻¹ ∈ B.closureSubring := fun b hb => by
    by_cases b0 : b = 0
    · rw [b0, inv_zero, map_zero]
      exact B.closureSubring.zero_mem
    have hP0 : B.P₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hW0 : B.W₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hx : B.W₀ b * B.P₀ b⁻¹ ∈ B.closureSubring := B.closureSubring.mul_mem hb (apply_mem_rangeClosure B.adm _)
    have h1 : ‖1 - B.W₀ b * B.P₀ b⁻¹‖ < 1 := by
      have e : 1 - B.W₀ b * B.P₀ b⁻¹ = (B.P₀ b - B.W₀ b) * (B.P₀ b)⁻¹ := by
        rw [map_inv₀]
        field_simp
      rw [e, norm_mul, norm_inv, norm_sub_rev, ← div_eq_mul_inv,
        div_lt_one (norm_pos_iff.2 hP0)]
      exact B.sg b b0
    have hxi := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) hx h1
    have e2 : B.W₀ b⁻¹ = B.P₀ b⁻¹ * (B.W₀ b * B.P₀ b⁻¹)⁻¹ := by
      simp only [map_inv₀]
      field_simp
    rw [e2]
    exact B.closureSubring.mul_mem (apply_mem_rangeClosure B.adm _) hxi
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [div_eq_mul_inv, map_mul]
  exact B.closureSubring.mul_mem ha (hinv b hb)

theorem isAdmissible_endPoint (B : LetterSetup.GaussBase k κ v U) : IsAdmissible v U B.W₀ B.c₀ := by
  refine ⟨fun f => (B.sg.norm_eq f).trans (B.adm.norm_Q f), B.adm.norm_c, ?_⟩
  have hU0 : U ≠ 0 := ne_zero_of_gaussBase B
  have hc := norm_eval₂_sub_lt_of_sameGraded B.gauss B.sg hU0
  rw [evalAt_eq_eval₂, ← B.adm.norm_U, evalAt_eq_eval₂]
  exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt hc

theorem evalAt_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (q : MvPolynomial (Fin N) K) : evalAt B.W₀ B.c₀ q ∈ B.closureSubring := by
  rw [evalAt_eq_eval₂]
  exact MvPolynomial.eval₂_mem (s := B.closureSubring) (fun i _ => endPoint_mem_closureSubring B _) fun i => param_mem_rangeClosure B.adm i

theorem awayLift_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (r : Localization.Away U) :
    awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r ∈ B.closureSubring := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow_eq_evalAt U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e
  have hU0 : U ≠ 0 := ne_zero_of_gaussBase B
  have hd := norm_eval₂_sub_lt_of_sameGraded B.gauss B.sg hU0
  rw [← evalAt_eq_eval₂, ← evalAt_eq_eval₂, B.adm.norm_U] at hd
  have hi : (evalAt B.P₀ B.c₀ U)⁻¹ ∈ B.closureSubring :=
    mem_rangeClosure_of_mul_pow_eq B.P₀ B.c₀ B.adm.evalAt_ne_zero 1 1 (by rw [pow_one, map_one, inv_mul_cancel₀ B.adm.evalAt_ne_zero])
  have hwi := Desingularization.AbsorbingWords.GenericFamilyEvaluation.inv_mem_of_norm_sub_lt B.closureSubring (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (evalAt_endPoint_mem B U) hi B.adm.norm_U hd
  have e2 : awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r = evalAt B.W₀ B.c₀ p * (evalAt B.W₀ B.c₀ U)⁻¹ ^ n := by
    rw [inv_pow, ← h1, mul_inv_cancel_right₀ (pow_ne_zero _ (isAdmissible_endPoint B).evalAt_ne_zero)]
  rw [e2]
  exact B.closureSubring.mul_mem (evalAt_endPoint_mem B p) (B.closureSubring.pow_mem hwi n)

theorem closureEval_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (x : B.closureSubring) : closureEval B.adm B.gauss (isAdmissible_endPoint B) x ∈ B.closureSubring :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_mem (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) _ (awayLift_endPoint_mem B) x

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains
