import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RadiusTorsor
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.BallShrinking
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open NNReal

namespace PointLiftDistance

theorem le_div_of_mul_le_of_pos {d m : ℝ≥0} {r : ℝ} (hm : 0 < m) (h : d * m ≤ r.toNNReal) :
    d ≤ (r / (m : ℝ)).toNNReal := by
  rcases le_or_gt 0 r with hr | hr
  · have h2 : (d : ℝ) ≤ r / (m : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hm)]
      have := NNReal.coe_le_coe.2 h
      rwa [NNReal.coe_mul, Real.coe_toNNReal _ hr] at this
    calc d = (d : ℝ).toNNReal := Real.toNNReal_coe.symm
      _ ≤ _ := Real.toNNReal_le_toNNReal h2
  · rw [Real.toNNReal_of_nonpos hr.le] at h
    have h0 : d * m = 0 := le_antisymm h zero_le
    rcases mul_eq_zero.1 h0 with h1 | h1
    · rw [h1]; exact zero_le
    · exact absurd h1 hm.ne'

end PointLiftDistance

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
