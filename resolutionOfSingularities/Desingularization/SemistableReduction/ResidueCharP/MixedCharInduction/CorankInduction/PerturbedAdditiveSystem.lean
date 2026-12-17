import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdditiveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.CorankInduction.FrobeniusNormEstimates
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace BallForm
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
namespace DynamicalFamily
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation
namespace GenericSolutions
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.BallNormStability.FamilyConjugation.AdditiveSystemSolutions hiding exists_additiveSystem_solution_near

theorem exists_near_solution_of_perturbed_additiveSystem {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] (p D : ℕ) [hp : Fact p.Prime]
    (hp1 : ‖(p : Ω)‖ < 1) (hsys : AdditiveSystemSolvable p Ω) {e : ℕ} (A A₀ B B₀ : Fin e → Fin e → ℕ → Ω) (hA : ∀ l j i, ‖A l j i‖ ≤ 1)
    (hdet : ‖(Matrix.of fun l j => A l j D).det‖ = 1) (hAA : ∀ l j i, ‖A l j i - A₀ l j i‖ < 1)
    (hBB : ∀ l j i, ‖B l j i - B₀ l j i‖ < 1) {ρ : ℝ} (hρ : 1 < ρ) (x z₀ : Fin e → Ω)
    (hx : ∀ j, ‖x j‖ ≤ ρ) (hz : ∀ j, ‖z₀ j‖ ≤ ρ) (h₀ : ∀ l, additiveSystemEval p D A₀ z₀ l + additiveSystemEval p D B₀ x l = 0) :
    ∃ z : Fin e → Ω, (∀ l, additiveSystemEval p D A z l + additiveSystemEval p D B x l = 0) ∧ ∀ j, ‖z₀ j - z j‖ < ρ := by
  have hd0 : (Matrix.of fun l j => A l j D).det ≠ 0 := by
    intro h; rw [h, norm_zero] at hdet; exact zero_ne_one hdet
  obtain ⟨z, hzs⟩ := hsys e D A hd0 (fun l => -additiveSystemEval p D B x l)
  refine ⟨z, fun l => by rw [hzs l, neg_add_cancel], ?_⟩
  have hsA := fun l => norm_additiveSystemEval_lt p D hp.out.pos _ hAA hρ z₀ hz l
  have hsB := fun l => norm_additiveSystemEval_lt p D hp.out.pos _ hBB hρ x hx l
  have he0 : ∀ l, additiveSystemEval p D A z l = additiveSystemEval p D A z₀ l - (additiveSystemEval p D (fun l j i => A l j i - A₀ l j i) z₀ l +
      additiveSystemEval p D (fun l j i => B l j i - B₀ l j i) x l) := fun l => by
    rw [hzs l, ← additiveSystemEval_sub_coeff, ← additiveSystemEval_sub_coeff]
    have := h₀ l
    linear_combination -this
  have hval : ∀ l, ‖additiveSystemEval p D A z l‖ ≤ ρ ^ p ^ D := fun l => by
    rw [he0 l]
    exact (FrobeniusNorm.norm_sub_le_max _ _).trans (max_le (FrobeniusNorm.norm_additiveSystem_le p D hp.out.pos A hA hρ z₀ hz l)
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hsA l).le (hsB l).le)))
  have hzb : ∀ j, ‖z j‖ ≤ ρ := fun j => by
    refine le_of_not_gt fun hj => ?_
    exact lt_irrefl _ (norm_lt_of_norm_additiveSystemEval_lt p D hp.out.two_le A hA hdet (hρ.trans hj) z (fun l => lt_of_le_of_lt (hval l)
      (pow_lt_pow_left₀ hj (zero_le_one.trans hρ.le) (pow_pos hp.out.pos D).ne')) j)
  refine norm_lt_of_norm_additiveSystemEval_lt p D hp.out.two_le A hA hdet hρ (z₀ - z) fun l => ?_
  have e1 : additiveSystemEval p D A (z₀ - z) l = (additiveSystemEval p D A (z₀ - z) l - (additiveSystemEval p D A z₀ l - additiveSystemEval p D A z l)) +
      (additiveSystemEval p D (fun l j i => A l j i - A₀ l j i) z₀ l + additiveSystemEval p D (fun l j i => B l j i - B₀ l j i) x l) := by
    have := he0 l
    linear_combination -this
  rw [e1]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
    (max_lt (FrobeniusNorm.norm_additiveSystem_sub_lt p D hp.out hp1 A hA hρ z₀ z hz hzb l)
      (lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (hsA l) (hsB l))))

end GenericSolutions
end DynamicalFamily
end BallForm
end Desingularization.SemistableReduction.MixedCharacteristicReduction.PushedValuation
