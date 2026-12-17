import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.MaxSeminormUntiltBound
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltNormApproximation
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltPropositions
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametric
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair

theorem pow_bounds_of_max_eq_max_pow (a b w U : ℝ) (M₀ d Q : ℕ) (hQ : 0 < Q) (hw0 : 0 < w) (hw1 : w < 1) (hwU : w ^ M₀ ≤ U)
    (ha0 : 0 ≤ a) (hE : max b (w ^ ((M₀ * d + 1) * Q)) = (max a (w ^ (M₀ * d + 1))) ^ Q) :
    (a ≤ U ^ d → b ≤ U ^ (d * Q)) ∧ (a < U ^ d → b < U ^ (d * Q)) ∧ (b < U ^ (d * Q) → a < U ^ d) := by
  have hU0 : 0 < U := lt_of_lt_of_le (pow_pos hw0 M₀) hwU
  have hUd : 0 < U ^ d := pow_pos hU0 d
  have hwm : w ^ (M₀ * d + 1) < U ^ d := by
    calc w ^ (M₀ * d + 1) = (w ^ M₀) ^ d * w := by rw [pow_succ, pow_mul]
      _ ≤ U ^ d * w :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg hw0.le _) hwU d) hw0.le
      _ < U ^ d * 1 := mul_lt_mul_of_pos_left hw1 hUd
      _ = U ^ d := mul_one _
  have hmax0 : 0 ≤ max a (w ^ (M₀ * d + 1)) := le_max_of_le_left ha0
  have eUQ : U ^ (d * Q) = (U ^ d) ^ Q := pow_mul U d Q
  refine ⟨fun ha => ?_, fun ha => ?_, fun hb => ?_⟩
  · rw [eUQ]
    calc b ≤ max b (w ^ ((M₀ * d + 1) * Q)) := le_max_left _ _
      _ = _ := hE
      _ ≤ (U ^ d) ^ Q := pow_le_pow_left₀ hmax0 (max_le ha hwm.le) Q
  · rw [eUQ]
    calc b ≤ max b (w ^ ((M₀ * d + 1) * Q)) := le_max_left _ _
      _ = _ := hE
      _ < (U ^ d) ^ Q := pow_lt_pow_left₀ (max_lt ha hwm) hmax0 hQ.ne'
  · have h1 : max b (w ^ ((M₀ * d + 1) * Q)) < (U ^ d) ^ Q := by
      rw [← eUQ]
      refine max_lt hb ?_
      rw [eUQ, pow_mul]
      exact pow_lt_pow_left₀ hwm (pow_nonneg hw0.le _) hQ.ne'
    rw [hE] at h1
    exact lt_of_le_of_lt (le_max_left _ _) (lt_of_pow_lt_pow_left₀ Q hUd.le h1)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltPairOfTiltPair
