import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.TransformedPoint
open Set MvPolynomial

namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure

open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.ResidueFieldOfClass Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.SphericallyComplete

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k (RealHahnSeriesField κ)]
  {v : AbsoluteValue K ℝ} {N : ℕ} (P₀ : K →ₐ[k] RealHahnSeriesField κ) (c₀ : Fin N → RealHahnSeriesField κ)

theorem mem_range_awayLift_iff {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : RealHahnSeriesField κ} :
    x ∈ range (awayLift U P₀ c₀ h) ↔ ∃ p n, x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
    exact ⟨p, n, awayLift_mul_pow U P₀ c₀ h e⟩
  · rintro ⟨p, n, e⟩
    have e2 := awayLift_mul_pow U P₀ c₀ h (IsLocalization.mk'_spec (Localization.Away U) p
      (⟨U ^ n, n, rfl⟩ : Submonoid.powers U))
    exact ⟨IsLocalization.mk' (Localization.Away U) p (⟨U ^ n, n, rfl⟩ : Submonoid.powers U),
      mul_right_cancel₀ (pow_ne_zero n h) (e2.trans e.symm)⟩

theorem mem_rangeClosure_of_mul_pow_eq {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) {x : RealHahnSeriesField κ} (p : MvPolynomial (Fin N) K)
    (n : ℕ) (e : x * evalAt P₀ c₀ U ^ n = evalAt P₀ c₀ p) : x ∈ rangeClosure (awayLift U P₀ c₀ h) := by
  obtain ⟨r, rfl⟩ := (mem_range_awayLift_iff P₀ c₀ h).2 ⟨p, n, e⟩
  exact mem_rangeClosure _ r

theorem evalAt_mem_rangeClosure {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) (p : MvPolynomial (Fin N) K) :
    evalAt P₀ c₀ p ∈ rangeClosure (awayLift U P₀ c₀ h) :=
  mem_rangeClosure_of_mul_pow_eq P₀ c₀ h p 0 (by rw [pow_zero, mul_one])

noncomputable def admissibleSubalgebra {U : MvPolynomial (Fin N) K} (h : evalAt P₀ c₀ U ≠ 0) : Subalgebra k (RealHahnSeriesField κ) :=
  { (rangeClosure (awayLift U P₀ c₀ h)).toSubsemiring with
    algebraMap_mem' := fun a => by
      have := evalAt_mem_rangeClosure P₀ c₀ h (C (algebraMap k K a))
      rwa [evalAt_C, AlgHom.commutes] at this }

theorem norm_eq_one_of_le_one_of_coeff_zero_ne_zero {x : RealHahnSeriesField κ} (hx : ‖x‖ ≤ 1) (hx0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 := by
  refine hx.antisymm ?_
  have := RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero hx0
  rwa [neg_zero, Real.exp_zero] at this

end

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.EvalOnClosure
