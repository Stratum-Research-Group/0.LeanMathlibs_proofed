import Foliation.AllRanks.Global.Stages.PresentationsAndZigzags
import Foliation.AllRanks.Resolution.InvariantChartTheoremsAnyUniverse
namespace Foliation.AllRanks.Resolution.DerivationDatum end Foliation.AllRanks.Resolution.DerivationDatum

noncomputable section

namespace Foliation.AllRanks.Global.Stages

open Resolution

theorem equivInvariantPair_refl (a : ℕ × List ℚ) : EquivInvariantPair a a := ⟨0, 0, rfl, rfl⟩

theorem equivInvariantPair_symm {a b : ℕ × List ℚ} (h : EquivInvariantPair a b) : EquivInvariantPair b a := by
  obtain ⟨k, k', h1, h2⟩ := h
  exact ⟨k', k, h1.symm, h2.symm⟩

theorem equivInvariantPair_trans {a b c : ℕ × List ℚ} (h : EquivInvariantPair a b) (h' : EquivInvariantPair b c) : EquivInvariantPair a c := by
  obtain ⟨k, k', h1, h2⟩ := h
  obtain ⟨j, j', h3, h4⟩ := h'
  refine ⟨j + k, k' + j', by omega, ?_⟩
  calc List.replicate (j + k) (1 : ℚ) ++ a.2 = List.replicate j 1 ++ (List.replicate k 1 ++ a.2) := by
          rw [← List.append_assoc, List.replicate_append_replicate]
    _ = List.replicate j 1 ++ (List.replicate k' 1 ++ b.2) := by rw [h2]
    _ = List.replicate k' 1 ++ (List.replicate j 1 ++ b.2) := by
          rw [← List.append_assoc, ← List.append_assoc, List.replicate_append_replicate,
            List.replicate_append_replicate, Nat.add_comm]
    _ = List.replicate k' 1 ++ (List.replicate j' 1 ++ c.2) := by rw [h4]
    _ = List.replicate (k' + j') (1 : ℚ) ++ c.2 := by
          rw [← List.append_assoc, List.replicate_append_replicate]

theorem equivInvariantPair_equivalence : Equivalence EquivInvariantPair :=
  ⟨equivInvariantPair_refl, equivInvariantPair_symm, equivInvariantPair_trans⟩

theorem equivInvariantPair_succ_one_cons (n : ℕ) (v : List ℚ) : EquivInvariantPair (n + 1, 1 :: v) (n, v) :=
  ⟨0, 1, by simp, rfl⟩

theorem finished_add_replicate_one_append_iff (n k : ℕ) (v : List ℚ) :
    IsFinishedValue (n + k) (List.replicate k 1 ++ v) ↔ IsFinishedValue n v := by
  unfold IsFinishedValue
  rw [Nat.add_comm, ← List.replicate_append_replicate]
  exact List.prefix_append_right_inj _

theorem finished_iff_of_equivInvariantPair {n n' : ℕ} {v v' : List ℚ} (h : EquivInvariantPair (n, v) (n', v')) :
    IsFinishedValue n v ↔ IsFinishedValue n' v' := by
  obtain ⟨k, k', h1, h2⟩ := h
  simp only at h1 h2
  rw [← finished_add_replicate_one_append_iff n k v, ← finished_add_replicate_one_append_iff n' k' v', h1, h2]

theorem invariantLexLt_of_finished_of_not_finished : ∀ (n : ℕ) (v w : List ℚ), IsFinishedValue n v → ¬ IsFinishedValue n w →
    (∀ b ∈ w, 1 ≤ b) → InvariantLexLt v w := by
  intro n
  induction n with
  | zero =>
    intro v w _ hw _
    exact absurd (List.nil_prefix) hw
  | succ n ih =>
    intro v w hv hw hge
    obtain ⟨t, rfl⟩ := hv
    cases w with
    | nil =>
      show List.map WithTop.some (List.replicate (n + 1) (1 : ℚ) ++ t) ++ [⊤] < List.map WithTop.some [] ++ [⊤]
      simp only [List.replicate_succ, List.cons_append, List.map_cons, List.map_nil, List.nil_append]
      rw [List.cons_lt_cons_iff]
      exact Or.inl (WithTop.coe_lt_top _)
    | cons b w1 =>
      show List.map WithTop.some (List.replicate (n + 1) (1 : ℚ) ++ t) ++ [⊤] <
        List.map WithTop.some (b :: w1) ++ [⊤]
      simp only [List.replicate_succ, List.cons_append, List.map_cons]
      rw [List.cons_lt_cons_iff]
      by_cases hb : b = 1
      · subst hb
        refine Or.inr ⟨rfl, ?_⟩
        have hw1 : ¬ IsFinishedValue n w1 := by
          intro h
          apply hw
          obtain ⟨t', ht'⟩ := h
          exact ⟨t', by rw [List.replicate_succ, List.cons_append, ht']⟩
        exact ih _ w1 ⟨t, rfl⟩ hw1 (fun b hb => hge b (List.mem_cons_of_mem _ hb))
      · left
        have h1 : (1 : ℚ) ≤ b := hge b List.mem_cons_self
        exact WithTop.coe_lt_coe.mpr (lt_of_le_of_ne h1 (Ne.symm hb))

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.one_le_of_mem_invariantList {M : Type*} [CommRing M] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M)
    (hq : q.IsPrime) (hR : Δ.ideal ≤ q) : ∀ xs, Δ.IsContactSystem q xs → ∀ b ∈ Δ.invariantList q xs, 1 ≤ b := by
  intro xs
  induction xs with
  | nil => intro _ b hb; simp [DerivationDatum.invariantList] at hb
  | cons x xs ih =>
    intro hc b hb
    have hc0 : Δ.IsContactSystem q xs := hc.1
    have hne : Δ.nextStageInvariant q xs ≠ ⊤ := hc.2.1
    simp only [DerivationDatum.invariantList, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact ih hc0 b hb
    · have hmax := (AnyUniverse.nextOrderAndContactExist Δ q hD hq hR xs hc0).2.2.2.1
      obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp hne
      rw [← ht] at hmax ⊢
      have h1 : ((1 : ℚ) : WithTop ℚ) ≤ (t : WithTop ℚ) := le_trans (by simp) hmax
      exact WithTop.coe_le_coe.mp h1

theorem _root_.Foliation.AllRanks.Resolution.DerivationDatum.one_le_of_mem_inv {M : Type*} [CommRing M] (Δ : DerivationDatum M) (hD : Δ.IsLieDatum) (q : Ideal M)
    (hq : q.IsPrime) (hR : Δ.ideal ≤ q) : ∀ b ∈ Δ.invariantAt q, 1 ≤ b := by
  intro b hb
  rw [DerivationDatum.invariantAt] at hb
  split_ifs at hb with h
  · exact DerivationDatum.one_le_of_mem_invariantList Δ hD q hq hR _ (Classical.choose_spec h).1 b hb
  · simp at hb

theorem finishedValueLtUnfinished : FinishedValueLtUnfinished := by
  refine ⟨fun n n' v v' h => finished_iff_of_equivInvariantPair h, ?_⟩
  intro M _ Δ n q q' hD hq hR hq' hR' hf hnf
  exact invariantLexLt_of_finished_of_not_finished n _ _ hf hnf (DerivationDatum.one_le_of_mem_inv Δ hD q' hq' hR')

end Foliation.AllRanks.Global.Stages

end
