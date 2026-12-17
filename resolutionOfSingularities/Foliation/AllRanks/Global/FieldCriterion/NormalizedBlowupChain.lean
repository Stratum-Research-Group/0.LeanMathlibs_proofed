import Foliation.AllRanks.Global.FieldCriterion.ResolutionChain

noncomputable section

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Compat.Algebra LocalGoodness Classical
open Curves.GlobalStep

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable {K : IntermediateField k E} {F : Submodule K (Derivation k K K)} {X : Model k K} {π : IdealSheaf k K}

theorem nbl_chain_eq_nbl [CharZero k] (ff : FrameData K F X π) (hβ : IsCoherentIdeal ff.model ff.β) (Ys : ℕ → Model k K)
    (cs : ℕ → IdealSheaf k K) (l : ℕ) (hY0 : ff.IsFrameOpen (Ys 0)) (hc : ∀ i < l, IsCoherentIdeal (Ys i) (cs i))
    (hcc : ∀ i < l, IsCosupportedIn (Ys i) (cs i) (pullback ff.model ff.β)) (hstep : ∀ i < l, Ys (i + 1) = normalizedBlowup (Ys i) (cs i)) :
    ∀ i ≤ l, (ff.IsFrameOpen (Ys i) ∧ tube ff.model ff.β (Ys i) = tube ff.model ff.β (Ys 0)) ∧
      (0 < i → ∃ a : IdealSheaf k K, IsCoherentIdeal (Ys 0) a ∧ IsCosupportedIn (Ys 0) a (pullback ff.model ff.β) ∧ Ys i = normalizedBlowup (Ys 0) a) := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨W', hW'B, hVW'⟩ := exists_isFrameBlowupModel_isOpenIn_of_isFrameOpen K F X π ff hY0
  have hL := FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W' (Ys 0) hW'B hVW'
  intro i
  induction i with
  | zero => exact fun _ => ⟨⟨hY0, rfl⟩, fun h => absurd h (lt_irrefl 0)⟩
  | succ i ih =>
    intro hi
    obtain ⟨⟨hYo, hT⟩, hA⟩ := ih (by omega)
    have hci := hc i (by omega)
    have hcci := hcc i (by omega)
    have hst := hstep i (by omega)
    obtain ⟨W'', hW''B, hYW''⟩ := exists_isFrameBlowupModel_isOpenIn_of_isFrameOpen K F X π ff hYo
    have hLi := FoliationFreePatching.normalizedBlowupStaysOpenInModel k K ff.model ff.β ff.isNormalVariety hβ W'' (Ys i) hW''B hYW'' (cs i) hci hcci
    have hO : ff.IsFrameOpen (Ys (i + 1)) := by
      rw [hst]; exact isFrameOpen_nbl ff hβ hYo hci hcci
    have hT' : tube ff.model ff.β (Ys (i + 1)) = tube ff.model ff.β (Ys 0) := by
      rw [hst, hLi.1.2.2.1, hT]
    refine ⟨⟨hO, hT'⟩, fun _ => ?_⟩
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      exact ⟨cs 0, hci, hcci, hst⟩
    · obtain ⟨a, ha, hac, hYa⟩ := hA hpos
      rw [hYa] at hci hcci
      obtain ⟨a', ha', hac', heq⟩ := (hL a ha hac).2 (cs i) hci hcci
      exact ⟨a', ha', hac', by rw [hst, hYa, heq]⟩

end Foliation.AllRanks.Global.FieldCriterion
