import LargeCharacteristic.WeightedCentre
import LargeCharacteristic.Foundations.CentreIdeals

noncomputable section

namespace LargeCharacteristic.CharZero

theorem limitLemmaLevels_exists {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 < w i) (A : ℝ) :
    ∃ Lev : Finset ℝ, (∀ b ∈ Lev, 0 ≤ b ∧ b ≤ A + ⨆ i, w i) ∧
      ∀ a : ℝ, 0 ≤ a → a ≤ A → ∃ b ∈ Lev, a ≤ b ∧
        ∀ γ : Fin n →₀ ℕ, (a ≤ exponentWeight w γ ↔ b ≤ exponentWeight w γ) := by
  classical
  have hw0 : ∀ i, 0 ≤ w i := fun i => (hw i).le
  have hfin := Centre.finite_exponentWeight_le w hw0 A
  have hsup : 0 ≤ ⨆ i, w i := Real.iSup_nonneg hw0
  refine ⟨(insert A hfin.toFinset).filter (fun b => 0 ≤ b), ?_, ?_⟩
  · intro b hb
    rw [Finset.mem_filter, Finset.mem_insert, Set.Finite.mem_toFinset] at hb
    refine ⟨hb.2, ?_⟩
    rcases hb.1 with rfl | ⟨_, hbA⟩
    · linarith
    · have hbA' : b ≤ A := Set.mem_Iic.1 hbA
      linarith
  · intro a ha0 haA
    by_cases hne : (hfin.toFinset.filter (fun v => a ≤ v)).Nonempty
    · have hm := Finset.mem_filter.1 ((hfin.toFinset.filter (fun v => a ≤ v)).min'_mem hne)
      have hmA : (hfin.toFinset.filter (fun v => a ≤ v)).min' hne ≤ A :=
        Set.mem_Iic.1 ((Set.Finite.mem_toFinset hfin).1 hm.1).2
      refine ⟨(hfin.toFinset.filter (fun v => a ≤ v)).min' hne, ?_, hm.2, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_insert_of_mem hm.1, ha0.trans hm.2⟩
      · intro γ
        constructor
        · intro h
          by_cases hγA : exponentWeight w γ ≤ A
          · apply Finset.min'_le
            rw [Finset.mem_filter, Set.Finite.mem_toFinset]
            exact ⟨⟨⟨γ, rfl⟩, Set.mem_Iic.2 hγA⟩, h⟩
          · exact hmA.trans (not_le.1 hγA).le
        · intro h
          exact hm.2.trans h
    · refine ⟨A, ?_, haA, ?_⟩
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_insert_self _ _, ha0.trans haA⟩
      · intro γ
        constructor
        · intro h
          by_contra hlt
          apply hne
          refine ⟨exponentWeight w γ, ?_⟩
          rw [Finset.mem_filter, Set.Finite.mem_toFinset]
          exact ⟨⟨⟨γ, rfl⟩, Set.mem_Iic.2 (not_le.1 hlt).le⟩, h⟩
        · intro h
          exact haA.trans h

end LargeCharacteristic.CharZero

end
