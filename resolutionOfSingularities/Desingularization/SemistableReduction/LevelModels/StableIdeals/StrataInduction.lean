import Desingularization.SemistableReduction.LevelModels.StableIdeals.StrataInductionConditions
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

theorem strictInduction_of_sncBelowStrataInsert (kk : Type u) [Field kk] [Desingularization.PerfectBaseField kk] (hF : StrataFinite kk) (hS : SncBelowStrataInsert kk)
    (h1 : OneIdealStableModelEq kk) : SncBelowStrataExists kk := by
  classical
  intro B φ N E hG
  obtain ⟨hfin, huniq, -⟩ := hF B φ N E hG
  have hbd : ∃ n, ∀ ξ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → r < n := by
    let f : Subalgebra kk B.K → ℕ := fun ξ =>
      if h : ∃ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r then Classical.choose h else 0
    have hsub : {r | ∃ ξ, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r} ⊆ f '' {ξ | ∃ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r} := by
      rintro r ⟨ξ, hξ⟩
      refine ⟨ξ, ⟨r, hξ⟩, ?_⟩
      have h : ∃ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r := ⟨r, hξ⟩
      show (if h : ∃ r, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r then Classical.choose h else 0) = r
      rw [dif_pos h]
      exact huniq ξ _ r (Classical.choose_spec h) hξ
    obtain ⟨M, hM⟩ := ((hfin.image f).subset hsub).bddAbove
    exact ⟨M + 1, fun ξ r h => Nat.lt_succ_of_le (hM ⟨ξ, h⟩)⟩
  obtain ⟨n, hn⟩ := hbd
  let P : ℕ → Prop := fun t => ∃ I, B.IsStableIdeal I ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I ∧
    ∀ ξ r, t < r → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R
  have step : ∀ t, P (t + 1) → P t := by
    intro t hP
    obtain ⟨I0, hI0, hiso0, hsnc0⟩ := hP
    let D : Set (Subalgebra kk B.K) := {ξ | ∃ r, t + 1 < r ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ r}
    have hDfin : D.Finite := hfin.subset (fun ξ h => by
      obtain ⟨r, -, hs⟩ := h
      exact ⟨r, hs⟩)
    have key : ∀ T : Finset (Subalgebra kk B.K), (∀ ξ ∈ T, Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ (t + 1)) →
        ∃ I, B.IsStableIdeal I ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.ContainsUnitLocus B φ I ∧
          ∀ ξ', (ξ' ∈ D ∨ ξ' ∈ T) → ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        intro _
        refine ⟨I0, hI0, hiso0, fun ξ' h => ?_⟩
        rcases h with ⟨r, hr, hs⟩ | h
        · exact hsnc0 ξ' r hr hs
        · exact absurd h (Finset.notMem_empty _)
      | @insert a T ha ih =>
        intro hT
        obtain ⟨I1, hI1, hiso1, hsnc1⟩ := ih (fun ξ hξ => hT ξ (Finset.mem_insert_of_mem hξ))
        have hmem : ∀ ξ' ∈ D ∪ (T : Set (Subalgebra kk B.K)),
            (∃ r', 0 < r' ∧ Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r') ∧ ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space I1, R ≤ ξ' → Desingularization.LogRegularModels.IsRegularWithNormalCrossings B.piIdeal R := by
          intro ξ' hξ'
          rcases hξ' with hD | hTm
          · obtain ⟨r, hr, hs⟩ := hD
            exact ⟨⟨r, by omega, hs⟩, hsnc1 ξ' (Or.inl ⟨r, hr, hs⟩)⟩
          · have hTm' : ξ' ∈ T := hTm
            exact ⟨⟨t + 1, Nat.succ_pos t, hT ξ' (Finset.mem_insert_of_mem hTm')⟩, hsnc1 ξ' (Or.inr hTm')⟩
        have hup : ∀ ξ' r', t + 1 < r' → Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ' r' → ξ' ∈ D ∪ (T : Set (Subalgebra kk B.K)) :=
          fun ξ' r' hr hs => Or.inl ⟨r', hr, hs⟩
        obtain ⟨I', hI', hiso', hsnc'⟩ := hS B φ N E I1 (D ∪ (T : Set (Subalgebra kk B.K))) a (t + 1) hG hI1 hiso1
          (hT a (Finset.mem_insert_self a T)) (Nat.succ_pos t) (hDfin.union T.finite_toSet) hmem hup
        refine ⟨I', hI', hiso', fun ξ' h => hsnc' ξ' ?_⟩
        rcases h with hD | hTm
        · exact Set.mem_insert_of_mem _ (Or.inl hD)
        · rcases Finset.mem_insert.1 hTm with rfl | hTm'
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Or.inr hTm')
    have hT0 : {ξ | Desingularization.SemistableReduction.BlowupFamilies.StableClosureSnc.IsStratumGenericPoint B φ ξ (t + 1)}.Finite := hfin.subset (fun ξ h => ⟨t + 1, h⟩)
    obtain ⟨I, hI, hiso, hsnc⟩ := key hT0.toFinset (fun ξ hξ => (hT0.mem_toFinset).1 hξ)
    refine ⟨I, hI, hiso, fun ξ r hr hs => hsnc ξ ?_⟩
    rcases Nat.lt_or_ge (t + 1) r with h | h
    · exact Or.inl ⟨r, h, hs⟩
    · have hr' : r = t + 1 := by omega
      subst hr'
      exact Or.inr ((hT0.mem_toFinset).2 hs)
  have hall : ∀ m t, n ≤ t + m → P t := by
    intro m
    induction m with
    | zero =>
      intro t ht
      refine ⟨oneIdeal, (h1 B).1, fun R hR _ => ?_, fun ξ r hr hs => ?_⟩
      · rw [(h1 B).2]; exact hR
      · exact absurd (hn ξ r hs) (by omega)
    | succ m ih =>
      intro t ht
      exact step t (ih (t + 1) (by omega))
  obtain ⟨I, hI, hiso, hsnc⟩ := hall n 0 (by omega)
  exact ⟨I, hI, hiso, fun ξ r hr hs => hsnc ξ r hr hs⟩

end Desingularization.SemistableReduction.LevelSubrings
