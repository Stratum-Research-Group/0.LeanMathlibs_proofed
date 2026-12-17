import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ChartSeminormTransfer
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltRootsNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
open NNReal

theorem max_sup_sup_congr {ι : Type*} {κ : ι → Type*} (T : Finset ι) (U : ∀ x, Finset (κ x))
    (F H : ∀ x, κ x → ℝ≥0) (t : ℝ≥0) (h : ∀ x ∈ T, ∀ i ∈ U x, max (F x i) t = max (H x i) t) :
    max (T.sup fun x => (U x).sup (F x)) t = max (T.sup fun x => (U x).sup (H x)) t := by
  have key : ∀ (F H : ∀ x, κ x → ℝ≥0),
      (∀ x ∈ T, ∀ i ∈ U x, max (F x i) t = max (H x i) t) →
      max (T.sup fun x => (U x).sup (F x)) t ≤ max (T.sup fun x => (U x).sup (H x)) t := by
    intro F H h
    refine max_le (Finset.sup_le fun x hx => Finset.sup_le fun i hi => ?_) (le_max_right _ _)
    calc F x i ≤ max (F x i) t := le_max_left _ _
      _ = max (H x i) t := h x hx i hi
      _ ≤ _ := max_le_max (le_trans (Finset.le_sup (f := H x) hi)
          (Finset.le_sup (f := fun x => (U x).sup (H x)) hx)) le_rfl
  exact le_antisymm (key F H h) (key H F fun x hx i hi => (h x hx i hi).symm)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QIdealTransferOnChartWithReduction
