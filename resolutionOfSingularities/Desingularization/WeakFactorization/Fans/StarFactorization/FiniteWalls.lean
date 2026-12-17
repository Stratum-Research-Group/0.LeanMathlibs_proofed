import Desingularization.WeakFactorization.Fans.StepProperties
import Desingularization.WeakFactorization.Fans.StarFactorization.MoveSteps
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.Fans.StarFactorization

open Relation

theorem reflTransGen_of_finite_walls {α : Type*} (P : ℚ → Prop) (W : Finset ℚ) (hW : ∀ a, a ∈ W ↔ P a) (D : ℚ → α)
    (r : α → α → Prop)
    (hconst : ∀ a b, ¬ P a → ¬ P b → a ≤ b → (∀ c, a ≤ c → c ≤ b → ¬ P c) → r (D a) (D b))
    (hcross : ∀ a b c, ¬ P a → ¬ P b → a < c → c < b → P c → (∀ d, a ≤ d → d ≤ b → d ≠ c → ¬ P d) →
      r (D a) (D b)) :
    ∀ n : ℕ, ∀ a b, ¬ P a → ¬ P b → a ≤ b → (W.filter (fun w => a < w ∧ w < b)).card = n →
      ReflTransGen r (D a) (D b) := by
  intro n
  induction n with
  | zero =>
    intro a b ha hb hab hcard
    refine ReflTransGen.single (hconst a b ha hb hab ?_)
    intro c hac hcb hc
    have hca : a ≠ c := fun h => ha (by rw [h]; exact hc)
    have hcb' : c ≠ b := fun h => hb (by rw [← h]; exact hc)
    have hmem : c ∈ W.filter (fun w => a < w ∧ w < b) :=
      Finset.mem_filter.mpr ⟨(hW c).mpr hc, lt_of_le_of_ne hac hca, lt_of_le_of_ne hcb hcb'⟩
    rw [Finset.card_eq_zero] at hcard
    rw [hcard] at hmem
    simp at hmem
  | succ n ih =>
    intro a b ha hb hab hcard
    set S := W.filter (fun w => a < w ∧ w < b) with hSdef
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos, hcard]; exact Nat.succ_pos n
    set c := S.min' hSne with hcdef
    have hcS : c ∈ S := Finset.min'_mem S hSne
    have hcS' := Finset.mem_filter.mp hcS
    have hPc : P c := (hW c).mp hcS'.1
    have hac : a < c := hcS'.2.1
    have hcb : c < b := hcS'.2.2
    set N := insert b (S.erase c) with hNdef
    have hNne : N.Nonempty := ⟨b, Finset.mem_insert_self _ _⟩
    set e := N.min' hNne with hedef
    have heb : e ≤ b := Finset.min'_le N b (Finset.mem_insert_self _ _)
    have hce : c < e := by
      have he : e ∈ N := Finset.min'_mem N hNne
      rcases Finset.mem_insert.mp he with h | h
      · rw [h]; exact hcb
      · have h' := Finset.mem_erase.mp h
        exact lt_of_le_of_ne (Finset.min'_le S e h'.2) (Ne.symm h'.1)
    have key : ∀ d, P d → a < d → d < b → d ≠ c → e ≤ d := by
      intro d hPd had hdb hdc
      apply Finset.min'_le N d
      exact Finset.mem_insert_of_mem
        (Finset.mem_erase.mpr ⟨hdc, Finset.mem_filter.mpr ⟨(hW d).mpr hPd, had, hdb⟩⟩)
    have hcm : c < (c + e) / 2 := by linarith
    have hme : (c + e) / 2 < e := by linarith
    set m := (c + e) / 2 with hmdef
    have hmb : m < b := lt_of_lt_of_le hme heb
    have hPm : ¬ P m := by
      intro hPm
      have := key m hPm (by linarith) hmb (ne_of_gt hcm)
      linarith
    have step : r (D a) (D m) := by
      refine hcross a m c ha hPm hac hcm hPc ?_
      intro d had hdm hdc hPd
      have had' : a < d := lt_of_le_of_ne had (fun h => ha (by rw [h]; exact hPd))
      have := key d hPd had' (lt_of_le_of_lt hdm hmb) hdc
      linarith
    have hfilt : W.filter (fun w => m < w ∧ w < b) = S.erase c := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_erase, hSdef]
      constructor
      · rintro ⟨hwW, hmw, hwb⟩
        exact ⟨ne_of_gt (lt_trans hcm hmw), hwW, by linarith, hwb⟩
      · rintro ⟨hwc, hwW, haw, hwb⟩
        have := key w ((hW w).mp hwW) haw hwb hwc
        exact ⟨hwW, by linarith, hwb⟩
    have hcard' : (W.filter (fun w => m < w ∧ w < b)).card = n := by
      rw [hfilt, Finset.card_erase_of_mem hcS, hcard]
      simp
    exact ReflTransGen.head step (ih m b hPm hb hmb.le hcard')

end Desingularization.WeakFactorization.Fans.StarFactorization
