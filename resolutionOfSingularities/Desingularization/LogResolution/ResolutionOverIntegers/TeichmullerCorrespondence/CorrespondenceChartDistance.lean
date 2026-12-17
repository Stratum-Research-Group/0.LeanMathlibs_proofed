import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltNormTeichmullerDifference
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist

open NNReal

theorem max_sup_le_max_sup {ι : Type*} [Fintype ι] (f g : ι → ℝ≥0) (E : ℝ≥0)
    (h : ∀ i, max (f i) E = max (g i) E) :
    max (Finset.univ.sup f) E ≤ max (Finset.univ.sup g) E :=
  max_le (Finset.sup_le fun i _ => (le_max_left (f i) E).trans ((h i).le.trans
    (max_le_max (Finset.le_sup (f := g) (Finset.mem_univ i)) le_rfl))) (le_max_right _ _)

theorem max_eq_max_of_le_max (D Dt B w : ℝ≥0) (h1 : D ≤ max (max w Dt) w) (h2 : Dt ≤ max (max w D) w)
    (h3 : Dt ≤ max B w) (h4 : B ≤ max Dt w) : max D w = max B w := by
  apply le_antisymm
  · refine max_le ?_ (le_max_right _ _)
    exact h1.trans (max_le (max_le (le_max_right _ _) h3) (le_max_right _ _))
  · refine max_le ?_ (le_max_right _ _)
    exact h4.trans (max_le (h2.trans (max_le (max_le (le_max_right _ _) (le_max_left _ _))
      (le_max_right _ _))) (le_max_right _ _))

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CorrespondencePreservesDist
