import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem simplicesCompatibleWithFaces_of_tightIffTightFace (h23 : TightIffTightFace) (hTightIffTightImage : TightIffTightImage) : SimplicesCompatibleWithFaces := by
  intro n r X s hX hs j i hji
  obtain ⟨u, hu0, hu⟩ := hX.fn j i hji
  have hAσ : ∀ a ∈ s.A i, a ∈ X.cellCone i := fun a ha => (hs.mem i a ha).2.1
  have hB0 : ∀ a, a ∈ (s.A j).image (X.g j i) ↔ a ∈ s.A i ∧ u a = 0 := by
    intro a
    rw [hs.compA j i hji a]
    constructor
    · rintro ⟨ha, hf⟩; exact ⟨ha, (hu a (hAσ a ha)).2 hf⟩
    · rintro ⟨ha, h0⟩; exact ⟨ha, (hu a (hAσ a ha)).1 h0⟩
  have hT := fun S => hTightIffTightImage (r j) (r i) (X.g j i) (s.A j) S (s.w j) (s.w i) (hX.inj j i hji)
    (fun a ha => hs.compw j i hji a ha)
  have hF := fun S (hS : S ⊆ (s.A j).image (X.g j i)) => h23 (r i) (s.A i) ((s.A j).image (X.g j i)) S
    (s.w i) u (fun a ha => hu0 a (hAσ a ha)) hB0 hS
  constructor
  · intro S hS
    obtain ⟨hSA, hTi⟩ := (hT S).1 hS
    exact (hF _ (Finset.image_subset_image hSA)).2 hTi
  · intro S' hS' hσ
    have hsub : S' ⊆ (s.A j).image (X.g j i) := fun p hp => (hs.compA j i hji p).2 ⟨hS'.1 hp, hσ p hp⟩
    have himg : ((s.A j).filter (fun a => X.g j i a ∈ S')).image (X.g j i) = S' := by
      ext p
      simp only [Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨a, ⟨_, ha⟩, rfl⟩; exact ha
      · intro hp
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (hsub hp)
        exact ⟨a, ⟨ha, hp⟩, rfl⟩
    refine ⟨(s.A j).filter (fun a => X.g j i a ∈ S'), ?_, himg⟩
    refine (hT _).2 ⟨Finset.filter_subset _ _, ?_⟩
    rw [himg]
    exact (hF S' hsub).1 hS'

end Desingularization.SemistableReduction.RationalConeComplexes
