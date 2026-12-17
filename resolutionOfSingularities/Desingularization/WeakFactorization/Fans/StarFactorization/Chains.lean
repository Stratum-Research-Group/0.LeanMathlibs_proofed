import Mathlib
namespace Desingularization.WeakFactorization.Fans.StarFactorization

open Relation

theorem reflTransGen_of_chain {α : Type*} (r : α → α → Prop) :
    ∀ (l : ℕ) (G : Fin (l + 1) → α), (∀ i : Fin l, r (G i.castSucc) (G i.succ)) →
      ReflTransGen r (G 0) (G (Fin.last l)) := by
  intro l
  induction l with
  | zero => intro G _; exact ReflTransGen.refl
  | succ n ih =>
    intro G hG
    have h1 := ih (fun i => G i.castSucc) (fun i => by simpa only [Fin.succ_castSucc] using hG i.castSucc)
    simp only [Fin.castSucc_zero] at h1
    have h2 := hG (Fin.last n)
    rw [Fin.succ_last] at h2
    exact h1.tail h2

theorem exists_chain_of_reflTransGen {α : Type*} (r : α → α → Prop) (P : α → Prop) (hP : ∀ x y, r x y → P x → P y)
    {a b : α} (h : ReflTransGen r a b) (ha : P a) :
    ∃ (l : ℕ) (G : Fin (l + 1) → α), G 0 = a ∧ G (Fin.last l) = b ∧ (∀ i, P (G i)) ∧
      ∀ i : Fin l, r (G i.castSucc) (G i.succ) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun _ => ha, fun i => i.elim0⟩
  | @tail b c _ hbc ih =>
    obtain ⟨l, G, h0, hl, hPG, hr⟩ := ih
    have hPb : P b := hl ▸ hPG (Fin.last l)
    refine ⟨l + 1, Fin.snoc (α := fun _ => α) G c, ?_, ?_, ?_, ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]; exact h0
    · exact Fin.snoc_last (α := fun _ => α) ..
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last]; exact hP b c hbc hPb
      · rw [Fin.snoc_castSucc]; exact hPG j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hl]; exact hbc
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]; exact hr j

end Desingularization.WeakFactorization.Fans.StarFactorization
