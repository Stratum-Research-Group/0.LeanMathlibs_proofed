import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTube
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.HomogeneousSupNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPrime
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence

theorem eq_of_max_pow_eq {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc0 : 0 ≤ c) (hc : c < 1)
    (h : ∀ m : ℕ, 0 < m → max a (c ^ m) = max b (c ^ m)) : a = b := by
  have key : ∀ x y : ℝ, 0 ≤ x → (∀ m : ℕ, 0 < m → max x (c ^ m) = max y (c ^ m)) → y ≤ x := by
    intro x y hx hxy
    by_contra hneg
    have hlt : x < y := not_le.1 hneg
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_lt hx hlt) hc
    have hc' : c ^ (n + 1) < y :=
      lt_of_le_of_lt (pow_le_pow_of_le_one hc0 hc.le (Nat.le_succ n)) hn
    have h2 : max x (c ^ (n + 1)) < y := max_lt hlt hc'
    rw [hxy (n + 1) n.succ_pos] at h2
    exact absurd (le_max_left y _) (not_le.2 h2)
  exact le_antisymm (key b a hb (fun m hm => (h m hm).symm)) (key a b ha h)

theorem sSup_max_const {ι : Type*} {P : ι → Prop} {F : ι → ℝ} {c : ℝ} (hne : ∃ i, P i)
    (hb : BddAbove {t | ∃ i, P i ∧ t = F i}) :
    sSup {t | ∃ i, P i ∧ t = max (F i) c} = max (sSup {t | ∃ i, P i ∧ t = F i}) c := by
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨B, hB⟩ := hb
  have hne1 : ({t | ∃ i, P i ∧ t = F i} : Set ℝ).Nonempty := ⟨F i0, i0, hi0, rfl⟩
  have hne2 : ({t | ∃ i, P i ∧ t = max (F i) c} : Set ℝ).Nonempty := ⟨_, i0, hi0, rfl⟩
  have hbdd2 : BddAbove {t | ∃ i, P i ∧ t = max (F i) c} := by
    refine ⟨max B c, ?_⟩
    rintro t ⟨i, hi, rfl⟩
    exact max_le_max (hB ⟨i, hi, rfl⟩) le_rfl
  apply le_antisymm
  · apply csSup_le hne2
    rintro t ⟨i, hi, rfl⟩
    exact max_le_max (le_csSup ⟨B, hB⟩ ⟨i, hi, rfl⟩) le_rfl
  · apply max_le
    · apply csSup_le hne1
      rintro t ⟨i, hi, rfl⟩
      exact (le_max_left _ _).trans (le_csSup hbdd2 ⟨i, hi, rfl⟩)
    · exact (le_max_right _ _).trans (le_csSup hbdd2 ⟨i0, hi0, rfl⟩)

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SupOverMovesIndependence
