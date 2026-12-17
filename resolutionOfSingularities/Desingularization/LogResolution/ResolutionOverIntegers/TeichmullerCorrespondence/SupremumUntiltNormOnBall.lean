import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormOnChart
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
open NNReal

theorem biSup_eq_coe_finset_sup {X : Type*} [Nonempty X] (T : Finset X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x) :
    (⨆ x ∈ T, g x) = ((T.sup fun x => (g x).toNNReal : ℝ≥0) : ℝ) := by
  have hin : ∀ x, (⨆ (_ : x ∈ T), g x) ≤ ((T.sup fun x => (g x).toNNReal : ℝ≥0) : ℝ) := fun x => by
    by_cases hx : x ∈ T
    · rw [ciSup_pos hx, ← Real.coe_toNNReal _ (hg x)]
      exact NNReal.coe_le_coe.2 (Finset.le_sup (f := fun x => (g x).toNNReal) hx)
    · rw [ciSup_neg hx, Real.sSup_empty]; exact NNReal.coe_nonneg _
  have hbdd : BddAbove (Set.range fun x => ⨆ (_ : x ∈ T), g x) :=
    ⟨_, by rintro _ ⟨x, rfl⟩; exact hin x⟩
  refine le_antisymm (ciSup_le hin) ?_
  rcases T.eq_empty_or_nonempty with hT | hT
  · subst hT
    simp only [Finset.sup_empty, bot_eq_zero', NNReal.coe_zero]
    obtain ⟨x⟩ := ‹Nonempty X›
    refine le_ciSup_of_le hbdd x ?_
    rw [ciSup_neg (Finset.notMem_empty x), Real.sSup_empty]
  · obtain ⟨x, hx, he⟩ := Finset.exists_mem_eq_sup T hT (fun x => (g x).toNNReal)
    rw [he, Real.coe_toNNReal _ (hg x)]
    exact le_ciSup_of_le hbdd x (by rw [ciSup_pos hx])

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SupNormOnBall
