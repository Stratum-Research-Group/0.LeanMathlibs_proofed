import Desingularization.SemistableReduction.ValuedFields.AdaptedFrames.OrthogonalDecomposition
open Filter Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {ι : Type*} {r : ℕ}

noncomputable def IsNonzero (A : Fin r → ι → E) (c : Fin r → E) : ℝ := ⨆ I, ‖∑ s, c s * A s I‖

variable {A : Fin r → ι → E} {B : ℝ} (hB : ∀ s I, ‖A s I‖ ≤ B)
include hB

lemma nonzeroOrder_bounded (c : Fin r → E) : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖) := by
  refine ⟨∑ s, ‖c s‖ * B, ?_⟩
  rintro _ ⟨I, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB s I) (norm_nonneg _)

lemma le_nonzeroOrder (c : Fin r → E) (I : ι) : ‖∑ s, c s * A s I‖ ≤ IsNonzero A c :=
  le_ciSup (nonzeroOrder_bounded hB c) I

omit hB in
lemma nonzeroOrder_nonneg [Nonempty ι] (c : Fin r → E) : 0 ≤ IsNonzero A c := by
  by_cases hb : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖)
  · exact (norm_nonneg _).trans (le_ciSup hb (Classical.arbitrary ι))
  · rw [IsNonzero, Real.iSup_of_not_bddAbove hb]

lemma nonzeroOrder_le [Nonempty ι] {c : Fin r → E} {C : ℝ} (h : ∀ I, ‖∑ s, c s * A s I‖ ≤ C) :
    IsNonzero A c ≤ C :=
  ciSup_le h

lemma nonzeroOrder_smul [Nonempty ι] (b : E) (c : Fin r → E) :
    IsNonzero A (fun s => b * c s) = ‖b‖ * IsNonzero A c := by
  unfold IsNonzero
  rw [Real.mul_iSup_of_nonneg (norm_nonneg b)]
  congr 1
  ext I
  rw [← norm_mul, Finset.mul_sum]
  simp_rw [mul_assoc]

lemma nonzeroOrder_le_max [Nonempty ι] (hB0 : 0 ≤ B) {c c' : Fin r → E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ‖c s - c' s‖ ≤ ε) : IsNonzero A c ≤ max (IsNonzero A c') (ε * B) := by
  refine nonzeroOrder_le hB fun I => ?_
  have e : ∑ s, c s * A s I = ∑ s, c' s * A s I + ∑ s, (c s - c' s) * A s I := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (le_nonzeroOrder hB c' I) ?_)
  refine norm_finset_sum_le _ _ (mul_nonneg hε hB0) fun s _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h s) (hB s I) (norm_nonneg _) hε

end
end Desingularization.SemistableReduction.RegularModels.AnalyticFrame.FrobeniusDecomposition
