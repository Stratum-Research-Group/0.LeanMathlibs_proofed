import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Mathlib.RingTheory.Unramified.Finite
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerLiftModPow
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
open NNReal

section

theorem biSup_coe_eq_coe_finset_sup {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) :
    (⨆ i ∈ T, ((g i : ℝ≥0) : ℝ)) = ((T.sup g : ℝ≥0) : ℝ) := by
  classical
  have hi : ∀ i, (⨆ (_ : i ∈ T), ((g i : ℝ≥0) : ℝ)) = (((if i ∈ T then g i else 0) : ℝ≥0) : ℝ) := by
    intro i
    by_cases h : i ∈ T
    · rw [ciSup_pos h, if_pos h]
    · rw [ciSup_neg h, Real.sSup_empty, if_neg h, NNReal.coe_zero]
  rw [iSup_congr hi, ← NNReal.coe_iSup]
  congr 1
  have hb : BddAbove (Set.range fun i => if i ∈ T then g i else (0 : ℝ≥0)) := by
    refine ⟨T.sup g, ?_⟩
    rintro _ ⟨j, rfl⟩
    dsimp only
    split_ifs with h
    · exact Finset.le_sup h
    · exact zero_le
  apply le_antisymm
  · refine ciSup_le' fun i => ?_
    split_ifs with h
    · exact Finset.le_sup h
    · exact zero_le
  · refine Finset.sup_le fun i hi => ?_
    exact le_ciSup_of_le hb i (by rw [if_pos hi])

theorem max_finset_sup_eq_max_sup_max {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) (c : ℝ≥0) :
    max (T.sup g) c = max (T.sup fun i => max (g i) c) c := by
  apply le_antisymm
  · exact max_le (Finset.sup_le fun i hi => le_max_of_le_left
      (Finset.le_sup_of_le hi (le_max_left _ _))) (le_max_right _ _)
  · exact max_le (Finset.sup_le fun i hi => max_le (le_max_of_le_left (Finset.le_sup hi))
      (le_max_right _ _)) (le_max_right _ _)

theorem finset_sup_pow {ι : Type*} (T : Finset ι) (g : ι → ℝ≥0) {Q : ℕ} (hQ : Q ≠ 0) :
    (T.sup g) ^ Q = T.sup fun i => g i ^ Q := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [zero_pow hQ]
  | insert a T ha ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ← ih]
    exact (pow_left_mono Q).map_max

theorem max_pow_eq_max_pow (a b : ℝ≥0) (Q : ℕ) : (max a b) ^ Q = max (a ^ Q) (b ^ Q) :=
  (pow_left_mono Q).map_max

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
