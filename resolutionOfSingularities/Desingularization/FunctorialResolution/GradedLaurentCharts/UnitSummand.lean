import Mathlib
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.UnitSummand
section

open IsLocalRing

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_perm_to_front (d : ℕ) (p : Fin d → Prop) [DecidablePred p] :
    ∃ (π : Fin d ≃ Fin d) (n0 : ℕ), n0 ≤ d ∧ ∀ j, p (π j) ↔ j.val < n0 := by
  set n0 := Fintype.card {j // p j}
  have hle : n0 ≤ d := by
    have := Fintype.card_subtype_le p; simpa using this
  have hc : Fintype.card {j // ¬ p j} = d - n0 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  let e1 : {j // p j} ≃ Fin n0 := Fintype.equivFin _
  let e2 : {j // ¬ p j} ≃ Fin (d - n0) := Fintype.equivFinOfCardEq hc
  have h : n0 + (d - n0) = d := by omega
  let π : Fin d ≃ Fin d := (finCongr h).symm.trans (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr e1.symm e2.symm).trans (Equiv.sumCompl p)))
  refine ⟨π, n0, hle, fun j => ?_⟩
  by_cases hj : j.val < n0
  · have hj' : (finCongr h).symm j = Fin.castAdd (d - n0) ⟨j.val, hj⟩ := Fin.ext (by simp)
    have : π j = (e1.symm ⟨j.val, hj⟩).1 := by
      simp only [π, Equiv.trans_apply, hj', finSumFinEquiv_symm_apply_castAdd, Equiv.sumCongr_apply,
        Sum.map_inl, Equiv.sumCompl_apply_inl]
    rw [this]
    exact ⟨fun _ => hj, fun _ => (e1.symm ⟨j.val, hj⟩).2⟩
  · have hj2 : j.val - n0 < d - n0 := by omega
    have hj' : (finCongr h).symm j = Fin.natAdd n0 ⟨j.val - n0, hj2⟩ := Fin.ext (by simp; omega)
    have : π j = (e2.symm ⟨j.val - n0, hj2⟩).1 := by
      simp only [π, Equiv.trans_apply, hj', finSumFinEquiv_symm_apply_natAdd, Equiv.sumCongr_apply,
        Sum.map_inr, Equiv.sumCompl_apply_inr]
    rw [this]
    exact ⟨fun h' => absurd h' (e2.symm ⟨j.val - n0, hj2⟩).2, fun h' => absurd h' hj⟩

theorem _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.exists_isUnit_of_sum_eq_one {U : Type*} [CommRing U] [IsLocalRing U] {ι : Type*} (s : Finset ι)
    (f : ι → U) (h : ∑ i ∈ s, f i = 1) : ∃ i ∈ s, IsUnit (f i) := by
  by_contra hne
  simp only [not_exists, not_and] at hne
  have : ∑ i ∈ s, f i ∈ maximalIdeal U :=
    Ideal.sum_mem _ (fun i hi => (IsLocalRing.mem_maximalIdeal _).mpr (hne i hi))
  rw [h] at this
  exact (maximalIdeal.isMaximal U).ne_top ((Ideal.eq_top_iff_one _).mpr this)

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.UnitSummand
