import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.IdentityPrincipleProperties
import Mathlib.RingTheory.GradedAlgebra.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.SeparatedSpace
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdjoinInverse
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem seminorm_eq_untiltFieldNorm_eval (X : UntiltPoint V k K') {f : K'} (h : f ∈ X.R) : X.seminorm f = (untiltFieldNorm V X.ξ (X.η ⟨f, h⟩) : ℝ) := by
  unfold UntiltPoint.seminorm; rw [dif_pos h]

theorem seminorm_nonneg (X : UntiltPoint V k K') (f : K') : 0 ≤ X.seminorm f := by
  unfold UntiltPoint.seminorm; split_ifs <;> simp

variable (hCy : UntiltFieldIsValued V)
include hCy

theorem seminorm_mul (X : UntiltPoint V k K') {f g : K'} (hf : f ∈ X.R) (hg : g ∈ X.R) :
    X.seminorm (f * g) = X.seminorm f * X.seminorm g := by
  rw [seminorm_eq_untiltFieldNorm_eval X hf, seminorm_eq_untiltFieldNorm_eval X hg, seminorm_eq_untiltFieldNorm_eval X (mul_mem hf hg)]
  have : (⟨f * g, mul_mem hf hg⟩ : X.R) = ⟨f, hf⟩ * ⟨g, hg⟩ := rfl
  rw [this, map_mul, (hCy X.ξ X.dist).2.2.1]; push_cast; rfl

theorem seminorm_add_le_max (X : UntiltPoint V k K') {f g : K'} (hf : f ∈ X.R) (hg : g ∈ X.R) :
    X.seminorm (f + g) ≤ max (X.seminorm f) (X.seminorm g) := by
  rw [seminorm_eq_untiltFieldNorm_eval X hf, seminorm_eq_untiltFieldNorm_eval X hg, seminorm_eq_untiltFieldNorm_eval X (add_mem hf hg)]
  have : (⟨f + g, add_mem hf hg⟩ : X.R) = ⟨f, hf⟩ + ⟨g, hg⟩ := rfl
  rw [this, map_add]
  have := (hCy X.ξ X.dist).2.2.2.1 (X.η ⟨f, hf⟩) (X.η ⟨g, hg⟩)
  rw [← NNReal.coe_max]; exact_mod_cast this

theorem seminorm_eq_zero_iff_not_isUnitIn (X : UntiltPoint V k K') {f : K'} (hf : f ∈ X.R) : X.seminorm f = 0 ↔ ¬ IsUnitIn X.R f := by
  rw [seminorm_eq_untiltFieldNorm_eval X hf, NNReal.coe_eq_zero, (hCy X.ξ X.dist).2.2.2.2.1, X.ker]

theorem seminorm_one (X : UntiltPoint V k K') : X.seminorm 1 = 1 := by
  have h1 : (1 : K') ∈ X.R := one_mem _
  have hu : IsUnitIn X.R (1 : K') := ⟨h1, one_ne_zero, by rw [inv_one]; exact h1⟩
  have hne : X.seminorm 1 ≠ 0 := fun h => ((seminorm_eq_zero_iff_not_isUnitIn hCy X h1).1 h) hu
  have hm := seminorm_mul hCy X h1 h1
  rw [mul_one] at hm
  have : X.seminorm 1 * (X.seminorm 1 - 1) = 0 := by rw [mul_sub, ← hm]; ring
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hne
  · linarith

theorem seminorm_le_one_of_eval_mem_untiltRing (X : UntiltPoint V k K') {f : K'} (hf : f ∈ X.R) (x : UntiltRing V X.ξ)
    (hx : algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) x = X.η ⟨f, hf⟩) : X.seminorm f ≤ 1 := by
  rw [seminorm_eq_untiltFieldNorm_eval X hf, ← hx]
  have := ((hCy X.ξ X.dist).2.2.2.2.2.2 (algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) x)).2 ⟨x, rfl⟩
  exact_mod_cast this

theorem isUnitIn_of_seminorm_ne_zero (X : UntiltPoint V k K') {f : K'} (hf : f ∈ X.R) (h : X.seminorm f ≠ 0) : IsUnitIn X.R f := by
  by_contra hc; exact h ((seminorm_eq_zero_iff_not_isUnitIn hCy X hf).2 hc)

theorem inv_mem_support_of_seminorm_eq_one (X : UntiltPoint V k K') {f : K'} (hf : f ∈ X.R) (h : X.seminorm f = 1) : f⁻¹ ∈ X.R ∧ X.seminorm f⁻¹ = 1 := by
  have hu := isUnitIn_of_seminorm_ne_zero hCy X hf (by rw [h]; exact one_ne_zero)
  refine ⟨hu.2.2, ?_⟩
  have := seminorm_mul hCy X hf hu.2.2
  rw [mul_inv_cancel₀ hu.2.1, seminorm_one hCy, h, one_mul] at this
  exact this.symm

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UnitBallSubalgebra
