import Mathlib
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness

variable {α β : Type*} [TopologicalSpace α] [TopologicalSpace β] [T2Space β]

theorem isConnected_of_lift {X : Set α} {Y : Set β} (π : α → β) (hπ : Continuous π) (hX : IsCompact X)
    (hXY : π '' X = Y) (γ : β → ℝ → β) (hγc : ∀ x ∈ Y, Continuous (γ x))
    (hγ0 : ∀ x ∈ Y, γ x 0 = x) (η : β) (hγ1 : ∀ x ∈ Y, γ x 1 = η)
    (hη : ∀ y₁ ∈ X, ∀ y₂ ∈ X, π y₁ = η → π y₂ = η → y₁ = y₂) (hηY : η ∈ Y)
    (hlift : ∀ x ∈ Y, ∀ r₀ ∈ Set.Ico (0 : ℝ) 1, ∀ y₀ ∈ X, π y₀ = γ x r₀ → ∀ W : Set α, IsOpen W →
      y₀ ∈ W → ∃ r ∈ Set.Ioc r₀ 1, ∃ y ∈ X ∩ W, π y = γ x r) :
    IsConnected X := by
  obtain ⟨yη, hyηX, hyη⟩ : ∃ y ∈ X, π y = η := by rw [← hXY] at hηY; exact hηY
  refine ⟨⟨yη, hyηX⟩, ?_⟩
  have key : ∀ u v : Set α, IsOpen u → IsOpen v → X ⊆ u ∪ v → yη ∈ v → (X ∩ (u ∩ v)) = ∅ →
      (X ∩ u) = ∅ := by
    intro u v hu hv hcov hyv hdis
    by_contra hne
    obtain ⟨y, hyX, hyu⟩ := Set.nonempty_iff_ne_empty.mpr hne
    set x := π y
    have hxY : x ∈ Y := by rw [← hXY]; exact ⟨y, hyX, rfl⟩
    have hXU : IsCompact (X ∩ u) := by
      have heq : X ∩ u = X ∩ vᶜ := by
        ext z; constructor
        · rintro ⟨hz, hzu⟩; refine ⟨hz, fun hzv => ?_⟩
          have hm : z ∈ X ∩ (u ∩ v) := ⟨hz, hzu, hzv⟩
          rw [hdis] at hm; exact hm
        · rintro ⟨hz, hzv⟩; exact ⟨hz, (hcov hz).resolve_right hzv⟩
      rw [heq]; exact hX.inter_right hv.isClosed_compl
    have hK : IsCompact (π '' (X ∩ u)) := hXU.image hπ
    set R := Set.Icc (0 : ℝ) 1 ∩ (γ x) ⁻¹' (π '' (X ∩ u))
    have hRc : IsCompact R :=
      isCompact_Icc.inter_right (hK.isClosed.preimage (hγc x hxY))
    have hR0 : (0 : ℝ) ∈ R := ⟨⟨le_rfl, zero_le_one⟩, by
      rw [Set.mem_preimage, hγ0 x hxY]; exact ⟨y, ⟨hyX, hyu⟩, rfl⟩⟩
    obtain ⟨r₀, hr₀R, hmax⟩ := hRc.exists_isGreatest ⟨0, hR0⟩
    obtain ⟨⟨h0r, hr1⟩, y₀, ⟨hy₀X, hy₀u⟩, hy₀⟩ := hr₀R
    have hr₀1 : r₀ < 1 := by
      rcases lt_or_eq_of_le hr1 with h | h
      · exact h
      · exfalso
        rw [h, hγ1 x hxY] at hy₀
        have hyy := hη y₀ hy₀X yη hyηX hy₀ hyη
        have hm : yη ∈ X ∩ (u ∩ v) := ⟨hyηX, by rw [← hyy]; exact hy₀u, hyv⟩
        rw [hdis] at hm; exact hm
    obtain ⟨r, ⟨hr₀r, hr1'⟩, y', ⟨hy'X, hy'u⟩, hy'⟩ :=
      hlift x hxY r₀ ⟨h0r, hr₀1⟩ y₀ hy₀X hy₀ u hu hy₀u
    have hrR : r ∈ R := ⟨⟨h0r.trans hr₀r.le, hr1'⟩, ⟨y', ⟨hy'X, hy'u⟩, hy'⟩⟩
    exact absurd (hmax hrR) (not_le.mpr hr₀r)
  intro u v hu hv hcov ⟨a, haX, hau⟩ ⟨b, hbX, hbv⟩
  by_contra hdis
  have hdis' : X ∩ (u ∩ v) = ∅ := Set.not_nonempty_iff_eq_empty.mp hdis
  rcases (hcov hyηX) with hyu | hyv
  · have h1 := key v u hv hu (by rw [Set.union_comm]; exact hcov) hyu
      (by rw [Set.inter_comm v u]; exact hdis')
    have hb : b ∈ X ∩ v := ⟨hbX, hbv⟩
    rw [h1] at hb; exact hb
  · have h1 := key u v hu hv hcov hyv hdis'
    have ha : a ∈ X ∩ u := ⟨haX, hau⟩
    rw [h1] at ha; exact ha

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.DiskConnectedness
