import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.UniversalSplitting.LineFlow
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.RegularModels.UniversalSplitting
open Desingularization.SemistableReduction.RegularModels.AdditiveCurves Desingularization.SemistableReduction.RegularModels.AdditiveCurves.GlobalFrames Desingularization.SemistableReduction.RegularModels.HullDynamics Desingularization.SemistableReduction.RegularModels.AffineSemistableModels Desingularization.SemistableReduction.RegularModels.UniversalSplitting.LineFlow

theorem visibleChartPredatum_of_isOrdinaryValuation {k : Type u} [Field k] [Desingularization.SemistableReduction.RegularModels.InfinitePerfectField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hOrdinaryValuation : IsOrdinaryValuation k p) (hValuationCriterion : ValuationCriterion k p) (hExistsModification : ExistsModification k p) (hHomsAgreeOnBase : HomsAgreeOnBase k p) (hHullNeighborhood : hullNeighborhood k) :
    VisibleChartPredatum k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hsj Y W hW
  have hbig := Y.T.big
  obtain ⟨hb, hc, hh⟩ := hHomsAgreeOnBase K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S hbig hF.sep
  obtain ⟨T, hT⟩ := ((hHullNeighborhood (j + 1) P (beta Y.S hj) hbig hb hc hh).1).exists
  set U : Fin (j + 1) → PowerSeries P := fun m => subst (line (Fin (j + 1)) P) (W.φ m) with hU
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hU1 : ∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ ∀ e, ‖PowerSeries.coeff e (U m)‖ ≤ 1 := by
    intro m
    refine ⟨?_, fun e => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, coeff_line, Finsupp.single_zero,
        coeff_zero_eq_constantCoeff_apply]
      exact (W.flow.1 m).2
    · rw [hU, coeff_line]; exact (W.flow.1 m).1 _
  have hU2 := fun m => line_flow Y.β' (Fin.last j) (W.lam : P) W.φ W.flow m
  have hU3 : ∃ m e, ‖PowerSeries.coeff e (U m)‖ = 1 := by
    obtain ⟨i, e, he, h1⟩ := hW
    refine ⟨i, e, ?_⟩
    rw [hU, coeff_line]
    have := W.φ_eq i e 0 he
    rw [Finsupp.mapDomain_zero, add_zero] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, Y.tay'_c]
    exact h1
  obtain ⟨ord, hord⟩ := hOrdinaryValuation (j + 1) P (beta Y.S hj) Y.β' Y.w T (Fin.last j) (W.lam : P) U hbig
    Y.st.quot Y.st.fac hc hT hlam hU1 hU2 hU3
  obtain ⟨N, c, hV⟩ := hValuationCriterion (j + 1) P (beta Y.S hj) T (Fin.last j) ord hbig hb hc hh hT hord
  exact hExistsModification K P v η hF.vff hF.thick hη n t j hj Y.S T N c hbig hF.sep hT hV

end Desingularization.SemistableReduction.RegularModels.UniversalSplitting
