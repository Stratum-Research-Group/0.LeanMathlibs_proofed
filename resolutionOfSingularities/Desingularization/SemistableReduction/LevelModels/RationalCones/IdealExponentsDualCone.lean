import Desingularization.SemistableReduction.LevelModels.RationalCones.DualConeMonoid

namespace Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
open Desingularization.SemistableReduction.KnudsenMumfordWaterman

theorem exists_finset_sub_mem_dualConeMonoid_of_mem_idealExponents {r₀ r : ℕ} (E : (Fin (r₀ + 1) → ℤ) ≃+ ((Fin r → ℤ) →+ ℤ)) {Vc : Finset (Fin r → ℤ)} {ℓ : (Fin r → ℤ) →+ ℤ} {c : ℕ}
    {T : Finset (Finset (Fin r → ℤ))} (h : IsUnimodularTriangulation Vc ℓ c T) (ω : (Fin r → ℤ) → ℤ) (k : ℕ) :
    ∃ F : Finset (Fin (r₀ + 1) → ℤ), (↑F ⊆ idealExponents E c T ω k) ∧ ∀ a ∈ idealExponents E c T ω k, ∃ f ∈ F, a - f ∈ dualConeMonoid E c Vc := by
  classical
  set I : Set (Fin (r₀ + 1) → ℤ) := idealExponents E c T ω k with hI
  let W := T.biUnion id
  let e : (Fin (r₀ + 1) → ℤ) → (W → ℕ) := fun a w => (powMonomialClass E c a w.1 - (c : ℤ) * (ω w.1 + k)).toNat
  let S : Set (W → ℕ) := e '' I
  have hfin : {x | Minimal (· ∈ S) x}.Finite :=
    (setOfPred_minimal_antichain _).finite_of_partiallyWellOrderedOn
      (Set.isPWO_of_wellQuasiOrderedLE _)
  let pre : (W → ℕ) → (Fin (r₀ + 1) → ℤ) := fun x =>
    if hx : ∃ a ∈ I, e a = x then hx.choose else 0
  refine ⟨hfin.toFinset.image pre, ?_, ?_⟩
  · intro f hf
    simp only [Finset.coe_image, Set.mem_image, Set.Finite.coe_toFinset] at hf
    obtain ⟨x, hx, rfl⟩ := hf
    have hx' : ∃ a ∈ I, e a = x := by
      obtain ⟨a, h1, h2⟩ := (show Minimal (· ∈ S) x from hx).prop
      exact ⟨a, h1, h2⟩
    simp only [pre, dif_pos hx']
    exact hx'.choose_spec.1
  · intro a ha
    obtain ⟨x, hxle, hxmin⟩ :=
      (Set.isPWO_of_wellQuasiOrderedLE S).exists_le_minimal (Set.mem_image_of_mem e ha)
    have hx' : ∃ b ∈ I, e b = x := by
      obtain ⟨b, h1, h2⟩ := hxmin.prop
      exact ⟨b, h1, h2⟩
    refine ⟨pre x, Finset.mem_image.2 ⟨x, by simpa using hxmin, rfl⟩, ?_⟩
    have hf := hx'.choose_spec
    have hpre : pre x = hx'.choose := dif_pos hx'
    rw [hpre]
    show ∀ v ∈ Vc, 0 ≤ powMonomialClass E c (a - hx'.choose) v
    apply nonneg_of_nonneg_on_cells h
    intro s hs w hw
    have hwW : w ∈ W := Finset.mem_biUnion.2 ⟨s, hs, hw⟩
    have h1 := hxle ⟨w, hwW⟩
    rw [← hf.2] at h1
    have h2 := hf.1 s hs w hw
    have h3 := ha s hs w hw
    simp only [e] at h1
    rw [map_sub, AddMonoidHom.sub_apply]
    omega

end Desingularization.SemistableReduction.LevelSubrings.PolyhedralStrata
