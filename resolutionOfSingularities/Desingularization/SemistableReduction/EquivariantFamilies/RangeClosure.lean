import Desingularization.SemistableReduction.EquivariantFamilies.TransportedPoint
open Set MvPolynomial

namespace Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure

open Desingularization.SemistableReduction.EquivariantActions.PointClassResidueField Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c₀ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ)

theorem mem_range_awayLift_iff {U : MvPolynomial (Fin N) K} (h : evalAtPoint P₀ c₀ U ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} :
    x ∈ range (awayLift U P₀ c₀ h) ↔ ∃ p n, x * evalAtPoint P₀ c₀ U ^ n = evalAtPoint P₀ c₀ p := by
  constructor
  · rintro ⟨r, rfl⟩
    obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
    exact ⟨p, n, awayLift_mul_pow U P₀ c₀ h e⟩
  · rintro ⟨p, n, e⟩
    let r := IsLocalization.mk' (Localization.Away U) p (⟨U ^ n, n, rfl⟩ : Submonoid.powers U)
    have e2 := awayLift_mul_pow U P₀ c₀ h (IsLocalization.mk'_spec (Localization.Away U) p
      (⟨U ^ n, n, rfl⟩ : Submonoid.powers U))
    exact ⟨r, mul_right_cancel₀ (pow_ne_zero n h) (e2.trans e.symm)⟩

theorem mem_rangeClosure_of_mul_pow_eq {U : MvPolynomial (Fin N) K} (h : evalAtPoint P₀ c₀ U ≠ 0) {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (p : MvPolynomial (Fin N) K)
    (n : ℕ) (e : x * evalAtPoint P₀ c₀ U ^ n = evalAtPoint P₀ c₀ p) : x ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h) := by
  obtain ⟨r, rfl⟩ := (mem_range_awayLift_iff P₀ c₀ h).2 ⟨p, n, e⟩
  exact Desingularization.AbsorbingWords.ContinuousExtensionToClosure.mem_rangeClosure _ r

theorem evalAtPoint_mem_rangeClosure {U : MvPolynomial (Fin N) K} (h : evalAtPoint P₀ c₀ U ≠ 0) (p : MvPolynomial (Fin N) K) :
    evalAtPoint P₀ c₀ p ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h) :=
  mem_rangeClosure_of_mul_pow_eq P₀ c₀ h p 0 (by rw [pow_zero, mul_one])

noncomputable def closureSubalgebra {U : MvPolynomial (Fin N) K} (h : evalAtPoint P₀ c₀ U ≠ 0) : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ) :=
  { (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U P₀ c₀ h)).toSubsemiring with
    algebraMap_mem' := fun a => by
      have := evalAtPoint_mem_rangeClosure P₀ c₀ h (C (algebraMap k K a))
      rwa [evalAtPoint_C, AlgHom.commutes] at this }

theorem norm_eq_one_of_coeff_zero_ne_zero {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : ‖x‖ ≤ 1) (hx0 : x.coeff 0 ≠ 0) : ‖x‖ = 1 := by
  refine hx.antisymm ?_
  have := Desingularization.AbsorbingWords.RealHahnSeries.exp_neg_le_norm_of_coeff_ne_zero hx0
  rwa [neg_zero, Real.exp_zero] at this

end

end Desingularization.SemistableReduction.EquivariantActions.SeriesEvaluationOnClosure
