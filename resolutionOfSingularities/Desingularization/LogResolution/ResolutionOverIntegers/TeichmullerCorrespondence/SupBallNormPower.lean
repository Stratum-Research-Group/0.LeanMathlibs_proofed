import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ShiftedChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Mathlib.RingTheory.Smooth.AdicCompletion
import Mathlib.RingTheory.Etale.Basic
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallRadiusBound
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Mathlib.RingTheory.AdicCompletion.Algebra
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistFunctoriality
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartEquationNorm
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.PolynomialGaussNormSup
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
open NNReal

namespace SupBallNormPowerEqTiltNorm

theorem max_sSup_range_pow_eq_max {ι : Type*} [Nonempty ι] (F G : ι → ℝ≥0) (t T M : ℝ≥0) (q : ℕ) (hq : q ≠ 0)
    (hF1 : ∀ i, F i ≤ 1) (hFG : ∀ i, max (F i) t ^ q = max (G i) T) (hGLeBound : ∀ i, G i ≤ M)
    (hMb : ∀ b, (∀ i, G i ≤ b) → M ≤ b) (hT : t ^ q = T) :
    max (sSup (Set.range F)) t ^ q = max M T := by
  have hbdd : BddAbove (Set.range F) := ⟨1, by rintro _ ⟨i, rfl⟩; exact hF1 i⟩
  have hmono : ∀ a b : ℝ≥0, a ≤ b → a ^ q ≤ b ^ q := fun a b h => pow_le_pow_left₀ zero_le h q
  apply le_antisymm
  · set z : ℝ≥0 := max M T ^ ((q : ℝ)⁻¹) with hz
    have hzq : z ^ q = max M T := NNReal.rpow_inv_natCast_pow _ hq
    have hFz : ∀ i, F i ≤ z := by
      intro i
      by_contra hlt
      push Not at hlt
      have h1 : z ^ q < F i ^ q := pow_lt_pow_left₀ hlt zero_le hq
      have h2 : F i ^ q ≤ max M T := by
        calc F i ^ q ≤ max (F i) t ^ q := hmono _ _ (le_max_left _ _)
          _ = max (G i) T := hFG i
          _ ≤ max M T := max_le_max (hGLeBound i) le_rfl
      rw [hzq] at h1
      exact absurd h1 (not_lt.2 h2)
    have hs : sSup (Set.range F) ≤ z :=
      csSup_le (Set.range_nonempty F) (by rintro _ ⟨i, rfl⟩; exact hFz i)
    calc max (sSup (Set.range F)) t ^ q ≤ max z t ^ q := hmono _ _ (max_le_max hs le_rfl)
      _ = max (z ^ q) (t ^ q) := by
        rcases le_total z t with h | h
        · rw [max_eq_right h, max_eq_right (hmono _ _ h)]
        · rw [max_eq_left h, max_eq_left (hmono _ _ h)]
      _ = max M T := by rw [hzq, hT, max_assoc, max_self]
  · refine max_le (hMb _ fun i => ?_) ?_
    · calc G i ≤ max (G i) T := le_max_left _ _
        _ = max (F i) t ^ q := (hFG i).symm
        _ ≤ _ := hmono _ _ (max_le_max (le_csSup hbdd ⟨i, rfl⟩) le_rfl)
    · rw [← hT]; exact hmono _ _ (le_max_right _ _)

end SupBallNormPowerEqTiltNorm

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
