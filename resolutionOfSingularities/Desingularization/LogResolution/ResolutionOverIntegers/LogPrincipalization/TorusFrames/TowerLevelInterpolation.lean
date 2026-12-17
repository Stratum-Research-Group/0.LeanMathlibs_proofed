import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

namespace ChainInterpolation

theorem exists_chain_of_forall_step {α : Sort*} (Q : ℝ → α → Prop) (S : α → α → Prop) (x : ℕ → ℝ) (d₀ : α)
    (h0 : Q (x 0) d₀) (hs : ∀ j e, Q (x j) e → ∃ e', S e e' ∧ Q (x (j + 1)) e') :
    ∀ L : ℕ, ∃ d : ℕ → α, d 0 = d₀ ∧ (∀ j ≤ L, Q (x j) (d j)) ∧ ∀ j < L, S (d j) (d (j + 1)) := by
  intro L
  induction L with
  | zero =>
    refine ⟨fun _ => d₀, rfl, fun j hj => ?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [Nat.le_zero.mp hj]; exact h0
  | succ L ih =>
    obtain ⟨d, hd0, hdQ, hdS⟩ := ih
    obtain ⟨e', hS', hQ'⟩ := hs L (d L) (hdQ L le_rfl)
    classical
    refine ⟨Function.update d (L + 1) e', ?_, fun j hj => ?_, fun j hj => ?_⟩
    · rw [Function.update_of_ne (Nat.succ_ne_zero L).symm]; exact hd0
    · by_cases hjL : j = L + 1
      · subst hjL; rw [Function.update_self]; exact hQ'
      · rw [Function.update_of_ne hjL]; exact hdQ j (by omega)
    · by_cases hjL : j = L
      · subst hjL
        rw [Function.update_self, Function.update_of_ne (Nat.succ_ne_self j).symm]; exact hS'
      · rw [Function.update_of_ne (by omega : j ≠ L + 1), Function.update_of_ne (by omega : j + 1 ≠ L + 1)]
        exact hdS j (by omega)

theorem interpolationLevels_spec (a' a : ℝ) (L : ℕ) (ha : a' < a) (hL : 0 < L) :
    (fun j : ℕ => a - (a - a') * j / L) 0 = a ∧ (fun j : ℕ => a - (a - a') * j / L) L = a' ∧
      ∀ j : ℕ, (fun j : ℕ => a - (a - a') * j / L) (j + 1) < (fun j : ℕ => a - (a - a') * j / L) j := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  refine ⟨by simp, ?_, fun j => ?_⟩
  · show a - (a - a') * (L : ℝ) / L = a'
    rw [mul_div_assoc, div_self (ne_of_gt hLr)]; ring
  · show a - (a - a') * ((j + 1 : ℕ) : ℝ) / L < a - (a - a') * (j : ℝ) / L
    have hq : 0 < (a - a') / L := div_pos (sub_pos.mpr ha) hLr
    push_cast
    rw [mul_add, add_div, mul_one]; linarith

end ChainInterpolation

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower
