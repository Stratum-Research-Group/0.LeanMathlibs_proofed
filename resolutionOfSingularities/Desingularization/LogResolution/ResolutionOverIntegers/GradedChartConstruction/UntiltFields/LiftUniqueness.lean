import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.GradedLocalTau
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.AdicCompleteSpanTeichmuller
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.WittVectorAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.GaussQuotientTeichmuller
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart NNReal

universe u

namespace CommonDivisor

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem exists_common_divisor_of_valuation_lt_one (V : PerfectCompleteValuation p O) {ι : Type*} (F : Finset ι) (d : ι → O)
    (hd : ∀ x ∈ F, V.v (d x) < 1) : ∃ ϖ : O, ϖ ≠ 0 ∧ V.v ϖ < 1 ∧ ∀ x ∈ F, ϖ ∣ d x := by
  classical
  set r : ℝ≥0 := max (1 / 2) (F.sup fun x => V.v (d x)) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr1 : r < 1 := max_lt (by norm_num) ((Finset.sup_lt_iff (by simp)).2 hd)
  obtain ⟨ϖ, hϖ⟩ := V.exists_val r hr0 hr1.le
  refine ⟨ϖ, ?_, hϖ ▸ hr1, fun x hx => V.dvd_of_le _ _ ?_⟩
  · rintro rfl
    rw [map_zero] at hϖ
    exact hr0.ne' hϖ.symm
  · rw [hϖ]
    exact le_trans (Finset.le_sup (f := fun x => V.v (d x)) hx) (le_max_right _ _)

end CommonDivisor

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.TorsorLiftUniqueness
