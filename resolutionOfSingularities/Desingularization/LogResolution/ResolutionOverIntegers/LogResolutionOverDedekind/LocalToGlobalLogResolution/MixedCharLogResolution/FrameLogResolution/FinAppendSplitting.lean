import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.RadicalOfDivisorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup

theorem exists_fin_append_equiv_split {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    ∃ (r₁ b : ℕ) (σ : Fin (r₁ + b) ≃ Fin n), (∀ i, ¬ P (σ (Fin.castAdd b i))) ∧ (∀ j, P (σ (Fin.natAdd r₁ j))) := by
  refine ⟨Fintype.card {i // ¬ P i}, Fintype.card {i // P i},
    finSumFinEquiv.symm.trans ((Equiv.sumCongr (Fintype.equivFin _).symm (Fintype.equivFin _).symm).trans
      ((Equiv.sumComm _ _).trans (Equiv.sumCompl P))), fun i => ?_, fun j => ?_⟩
  · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply, Sum.map_inl,
      Equiv.sumComm_apply, Sum.swap_inl, Equiv.sumCompl_apply_inr]
    exact ((Fintype.equivFin _).symm i).2
  · simp only [Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumComm_apply, Sum.swap_inr, Equiv.sumCompl_apply_inl]
    exact ((Fintype.equivFin _).symm j).2

theorem exists_natAdd_eq_iff {r₁ b : ℕ} (Pr : Fin (r₁ + b) → Prop) (h1 : ∀ i, ¬ Pr (Fin.castAdd b i))
    (h2 : ∀ j, Pr (Fin.natAdd r₁ j)) (i : Fin (r₁ + b)) : (∃ j, Fin.natAdd r₁ j = i) ↔ Pr i := by
  induction i using Fin.addCases with
  | left i =>
    refine ⟨fun ⟨j, hj⟩ => absurd hj ?_, fun h => absurd h (h1 i)⟩
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  | right j => exact ⟨fun _ => h2 j, fun _ => ⟨j, rfl⟩⟩

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SplitChartBlowup
