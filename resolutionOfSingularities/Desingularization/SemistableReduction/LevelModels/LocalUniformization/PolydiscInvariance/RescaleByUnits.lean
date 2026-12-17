import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.LogTranslation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
section
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem coeff_rescaleBy (v : K) (τ : K → MvPowerSeries σ K) (f : K) (d : σ →₀ ℕ) :
    coeff d (rescaleBy (fun _ => v) τ f) = v ^ Finsupp.degree d * coeff d (τ f) := by
  simp only [rescaleBy, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

theorem toFun_pow {w : SeminormPoint vk K} {f : K} (hf : f ∈ w.R) (n : ℕ) : w.v (f ^ n) = w.v f ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hf n) f hf, ih, pow_succ]

theorem false_of_lt_of_pow_mul_eq {V r C M : ℝ} {n : ℕ} (hV : 0 ≤ V) (hr : V < r) (hn : n ≠ 0) (hC : 0 ≤ C)
    (h1 : V ^ n * C = M) (h2 : C * r ^ n ≤ M) (hM : 0 < M) : False := by
  have hlt : V ^ n < r ^ n := pow_lt_pow_left₀ hr hV hn
  have hC0 : 0 < C := by
    rcases hC.lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at h1
      linarith
  nlinarith

theorem toFun_pos_of_isUnitIn {w : SeminormPoint vk K} {f : K} (hf : IsUnitIn w.R f) : 0 < w.v f := by
  rcases (w.nonneg f).lt_or_eq with h | h
  · exact h
  · exact absurd ((w.supp f hf.1).1 h.symm) (not_not.2 hf)

theorem isUnitIn_div {R : Subalgebra vk.integer K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) :
    IsUnitIn R (a / b) :=
  ⟨by rw [div_eq_mul_inv]; exact mul_mem ha.1 hb.2.2, div_ne_zero ha.2.1 hb.2.1,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem hb.1 ha.2.2⟩

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.NormConstantOnBallIff
