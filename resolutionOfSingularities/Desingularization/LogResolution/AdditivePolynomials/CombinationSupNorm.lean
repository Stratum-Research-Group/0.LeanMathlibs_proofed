import Desingularization.LogResolution.AdditivePolynomials.OrthogonalDecomposition
open Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {ι : Type*} {r : ℕ}

noncomputable def combinationSupNorm (A : Fin r → ι → E) (c : Fin r → E) : ℝ := ⨆ I, ‖∑ s, c s * A s I‖

variable {A : Fin r → ι → E} {B : ℝ} (hB : ∀ s I, ‖A s I‖ ≤ B)
include hB

lemma bddAbove_range_norm_sum_mul (c : Fin r → E) : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖) := by
  refine ⟨∑ s, ‖c s‖ * B, ?_⟩
  rintro _ ⟨I, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB s I) (norm_nonneg _)

lemma norm_sum_mul_le_combinationSupNorm (c : Fin r → E) (I : ι) : ‖∑ s, c s * A s I‖ ≤ combinationSupNorm A c := le_ciSup (bddAbove_range_norm_sum_mul hB c) I

omit hB in
lemma combinationSupNorm_nonneg [Nonempty ι] (c : Fin r → E) : 0 ≤ combinationSupNorm A c := by
  by_cases hb : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖)
  · exact (norm_nonneg _).trans (le_ciSup hb (Classical.arbitrary ι))
  · rw [combinationSupNorm, Real.iSup_of_not_bddAbove hb]

lemma combinationSupNorm_le [Nonempty ι] {c : Fin r → E} {C : ℝ} (h : ∀ I, ‖∑ s, c s * A s I‖ ≤ C) : combinationSupNorm A c ≤ C :=
  ciSup_le h

lemma combinationSupNorm_mul_left [Nonempty ι] (b : E) (c : Fin r → E) : combinationSupNorm A (fun s => b * c s) = ‖b‖ * combinationSupNorm A c := by
  unfold combinationSupNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg b)]
  congr 1
  ext I
  rw [← norm_mul, Finset.mul_sum]
  simp_rw [mul_assoc]

lemma combinationSupNorm_le_max [Nonempty ι] (hB0 : 0 ≤ B) {c c' : Fin r → E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ‖c s - c' s‖ ≤ ε) : combinationSupNorm A c ≤ max (combinationSupNorm A c') (ε * B) := by
  refine combinationSupNorm_le hB fun I => ?_
  have e : ∑ s, c s * A s I = ∑ s, c' s * A s I + ∑ s, (c s - c' s) * A s I := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_sum_mul_le_combinationSupNorm hB c' I) ?_)
  refine norm_sum_le_of_ultrametric _ _ (mul_nonneg hε hB0) fun s _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h s) (hB s I) (norm_nonneg _) hε

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
