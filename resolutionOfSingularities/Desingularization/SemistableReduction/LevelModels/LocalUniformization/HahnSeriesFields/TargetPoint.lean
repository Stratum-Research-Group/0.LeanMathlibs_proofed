import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.GradedTrivialAutomorphism
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete
universe u

section
variable {k₀ k K κ : Type u} [Field k₀] [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k₀ κ] [Algebra k₀ k] [Algebra k (RealHahnSeriesField κ)] [hT : CoeffsInBaseField k₀ k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

def withEndPoint (B : EvalOnClosure.BaseData k κ v U) (W : K →ₐ[k] RealHahnSeriesField κ) (sg : HasSameLeadingTerms B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b) : EvalOnClosure.BaseData k κ v U :=
  { B with W₀ := W, sg := sg, frac := frac }

theorem transformedPoint_congr (B : EvalOnClosure.BaseData k κ v U) {Q₁ Q₂ : K →ₐ[k] RealHahnSeriesField κ} {c₁ c₂ : Fin N → RealHahnSeriesField κ} (hQ : Q₁ = Q₂)
    (hc : c₁ = c₂) (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) : B.transformedPoint h₁ = B.transformedPoint h₂ := by
  subst hQ hc
  rfl

theorem away_ne_zero (B : EvalOnClosure.BaseData k κ v U) : U ≠ 0 := by
  intro h
  apply B.adm.evalAt_ne_zero
  have key : ∀ V : MvPolynomial (Fin N) K, V = 0 → evalAt B.P₀ B.c₀ V = 0 := fun V hV => by
    rw [hV, map_zero]
  exact key U h

theorem targetPoint_mem_admissibleSubring (B : EvalOnClosure.BaseData k κ v U) (z : K) : B.W₀ z ∈ B.admissibleSubring := by
  have hinv : ∀ b, B.W₀ b ∈ B.admissibleSubring → B.W₀ b⁻¹ ∈ B.admissibleSubring := fun b hb => by
    by_cases b0 : b = 0
    · rw [b0, inv_zero, map_zero]
      exact B.admissibleSubring.zero_mem
    have hP0 : B.P₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hW0 : B.W₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hx : B.W₀ b * B.P₀ b⁻¹ ∈ B.admissibleSubring := B.admissibleSubring.mul_mem hb (point_apply_mem_rangeClosure B.adm _)
    have h1 : ‖1 - B.W₀ b * B.P₀ b⁻¹‖ < 1 := by
      have e : 1 - B.W₀ b * B.P₀ b⁻¹ = (B.P₀ b - B.W₀ b) * (B.P₀ b)⁻¹ := by
        rw [map_inv₀]
        field_simp
      rw [e, norm_mul, norm_inv, norm_sub_rev, ← div_eq_mul_inv,
        div_lt_one (norm_pos_iff.2 hP0)]
      exact B.sg b b0
    have hxi := inv_mem_of_isClosed_of_norm_one_sub_lt_one (isClosed_rangeClosure _) hx h1
    have e2 : B.W₀ b⁻¹ = B.P₀ b⁻¹ * (B.W₀ b * B.P₀ b⁻¹)⁻¹ := by
      simp only [map_inv₀]
      field_simp
    rw [e2]
    exact B.admissibleSubring.mul_mem (point_apply_mem_rangeClosure B.adm _) hxi
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [div_eq_mul_inv, map_mul]
  exact B.admissibleSubring.mul_mem ha (hinv b hb)

theorem isAdmissible_targetPoint (B : EvalOnClosure.BaseData k κ v U) : IsAdmissible v U B.W₀ B.c₀ := by
  refine ⟨fun f => (B.sg.norm_eq f).trans (B.adm.norm_Q f), B.adm.norm_c, ?_⟩
  have hU0 : U ≠ 0 := away_ne_zero B
  have hc := norm_eval₂_sub_lt_of_hasSameLeadingTerms B.gauss B.sg hU0
  rw [evalAt_apply, ← B.adm.norm_U, evalAt_apply]
  exact norm_eq_of_norm_sub_lt hc

theorem evalAt_targetPoint_mem_admissibleSubring (B : EvalOnClosure.BaseData k κ v U) (q : MvPolynomial (Fin N) K) : evalAt B.W₀ B.c₀ q ∈ B.admissibleSubring := by
  rw [evalAt_apply]
  exact MvPolynomial.eval₂_mem (s := B.admissibleSubring) (fun i _ => targetPoint_mem_admissibleSubring B _) fun i => param_mem_rangeClosure B.adm i

theorem awayLift_targetPoint_mem_admissibleSubring (B : EvalOnClosure.BaseData k κ v U) (r : Localization.Away U) :
    awayLift U B.W₀ B.c₀ (isAdmissible_targetPoint B).evalAt_ne_zero r ∈ B.admissibleSubring := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow U B.W₀ B.c₀ (isAdmissible_targetPoint B).evalAt_ne_zero e
  have hU0 : U ≠ 0 := away_ne_zero B
  have hd := norm_eval₂_sub_lt_of_hasSameLeadingTerms B.gauss B.sg hU0
  rw [← evalAt_apply, ← evalAt_apply, B.adm.norm_U] at hd
  have hi : (evalAt B.P₀ B.c₀ U)⁻¹ ∈ B.admissibleSubring :=
    mem_rangeClosure_of_mul_pow_eq B.P₀ B.c₀ B.adm.evalAt_ne_zero 1 1 (by rw [pow_one, map_one, inv_mul_cancel₀ B.adm.evalAt_ne_zero])
  have hwi := GenericTuple.inv_mem_of_norm_sub_lt B.admissibleSubring (isClosed_rangeClosure _) (evalAt_targetPoint_mem_admissibleSubring B U) hi B.adm.norm_U hd
  have e2 : awayLift U B.W₀ B.c₀ (isAdmissible_targetPoint B).evalAt_ne_zero r = evalAt B.W₀ B.c₀ p * (evalAt B.W₀ B.c₀ U)⁻¹ ^ n := by
    rw [inv_pow, ← h1, mul_inv_cancel_right₀ (pow_ne_zero _ (isAdmissible_targetPoint B).evalAt_ne_zero)]
  rw [e2]
  exact B.admissibleSubring.mul_mem (evalAt_targetPoint_mem_admissibleSubring B p) (B.admissibleSubring.pow_mem hwi n)

theorem evalOnClosure_mem_admissibleSubring (B : EvalOnClosure.BaseData k κ v U) (x : B.admissibleSubring) : evalOnClosure B.adm B.gauss (isAdmissible_targetPoint B) x ∈ B.admissibleSubring :=
  extendToClosure_mem (isClosed_rangeClosure _) _ (awayLift_targetPoint_mem_admissibleSubring B) x

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.MoveChains
