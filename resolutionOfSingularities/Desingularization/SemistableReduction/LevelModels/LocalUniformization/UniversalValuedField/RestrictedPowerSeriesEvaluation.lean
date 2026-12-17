import Desingularization.SemistableReduction.LocalUniformization.PosCharLocalUniformization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.UniversalValuedField.GaussField
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames.ConvergentPowerSeries

section
variable {ι : Type*} {P : Type u} [NormedField P] [IsUltrametricDist P]

instance (priority := 50) instNonarchimedeanRingOfIsUltrametricDist : NonarchimedeanRing P :=
  { is_nonarchimedean := NonarchimedeanAddGroup.is_nonarchimedean }

lemma norm_tsum_le_of_forall_norm_le {t : ι → P} {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ‖t i‖ ≤ C) :
    ‖∑' i, t i‖ ≤ C := by
  classical
  by_cases hs : Summable t
  · have hcl : IsClosed {x : P | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
    exact hcl.mem_of_tendsto hs.hasSum (Eventually.of_forall fun s =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)
  · rw [tsum_eq_zero_of_not_summable hs, norm_zero]
    exact hC

end

section
variable {σ : Type} {P : Type u} [NormedField P]

noncomputable def monomialProd (a : σ → P) (I : σ →₀ ℕ) : P := I.prod fun m e => a m ^ e

lemma evalAt_eq_tsum (a : σ → P) (f : MvPowerSeries σ P) :
    evalAt a f = ∑' I, coeff I f * monomialProd a I := rfl

end

end Desingularization.SemistableReduction.TerminalPresentations.AnalyticFrames.ConvergentPowerSeries
