import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.DerivationLifting.LineThroughOriginSubstitution
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.SeparableLocus Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.SemistableReduction.UniversalPolydiscs Desingularization.SemistableReduction.AffinoidFrames Desingularization.SemistableReduction.ArtinSchreierDiscs.LineFlowSubstitution

theorem powerSeriesModelOfVisible_of_existsModelOfKernelCoordinates {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hOrderFunction : ExistsOrderFunctionOfUnitCoeffArc k p) (hKernelCoords : ExistsKernelCoordinates k p) (hExistsModel : ExistsModelOfKernelCoordinates k p) (hBaseMapHomogeneous : BaseMapHomogeneous k p) (hHN : HasseDerivNormAtOrigin k) :
    PowerSeriesModelOfVisible k p := by
  intro K P _ _ _ _ _ v η n t s j hj hη hF hsj Y W hW
  have hbig := Y.T.big
  obtain ⟨hb, hc, hh⟩ := hBaseMapHomogeneous K P v η hF.vff hF.thick hη n t (j + 1) hj Y.S hbig hF.sep
  obtain ⟨T, hT⟩ := ((hHN (j + 1) P (baseMap Y.S hj) hbig hb hc hh).1).exists
  set U : Fin (j + 1) → PowerSeries P := fun m => subst (lineThroughOrigin (Fin (j + 1)) P) (W.φ m) with hU
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hU1 : ∀ m, PowerSeries.constantCoeff (U m) = 0 ∧ ∀ e, ‖PowerSeries.coeff e (U m)‖ ≤ 1 := by
    intro m
    refine ⟨?_, fun e => ?_⟩
    · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hU, coeff_subst_lineThroughOrigin, Finsupp.single_zero,
        coeff_zero_eq_constantCoeff_apply]
      exact (W.flow.1 m).2
    · rw [hU, coeff_subst_lineThroughOrigin]
      exact (W.flow.1 m).1 _
  have hU2 := fun m => subst_lineThroughOrigin_of_isLineFlow Y.β' (Fin.last j) (W.lam : P) W.φ W.flow m
  have hU3 : ∃ m e, ‖PowerSeries.coeff e (U m)‖ = 1 := by
    obtain ⟨i, e, he, h1⟩ := hW
    refine ⟨i, e, ?_⟩
    rw [hU, coeff_subst_lineThroughOrigin]
    have := W.φ_eq i e 0 he
    rw [Finsupp.mapDomain_zero, add_zero] at this
    rw [this, coeff_zero_eq_constantCoeff_apply, Y.tay'_c]
    exact h1
  obtain ⟨ord, hord⟩ := hOrderFunction (j + 1) P (baseMap Y.S hj) Y.β' Y.w T (Fin.last j) (W.lam : P) U hbig
    Y.st.quot Y.st.fac hc hT hlam hU1 hU2 hU3
  obtain ⟨N, c, hV⟩ := hKernelCoords (j + 1) P (baseMap Y.S hj) T (Fin.last j) ord hbig hb hc hh hT hord
  exact hExistsModel K P v η hF.vff hF.thick hη n t j hj Y.S T N c hbig hF.sep hT hV

end Desingularization.SemistableReduction.ArtinSchreierDiscs
