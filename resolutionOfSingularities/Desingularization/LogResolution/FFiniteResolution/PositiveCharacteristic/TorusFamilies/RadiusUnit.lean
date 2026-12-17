import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
theorem exists_mem_right_of_forall₂ {α β : Type*} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') {a : α}
    (ha : a ∈ l) : ∃ b ∈ l', r a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, hr⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩
theorem exists_mem_left_of_forall₂ {α β : Type*} {r : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ r l l') {b : β}
    (hb : b ∈ l') : ∃ a ∈ l, r a b := exists_mem_right_of_forall₂ h.flip hb

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
theorem isUnitIn_radius_of_inducesPresentation {R₀ R₁ : Subalgebra k K} {R' : Subalgebra k K'} (ρ : R₀ →ₐ[k] K') (h : R₁ ≤ R₀)
    (hR' : ∀ f (hf : f ∈ R₁), ρ ⟨f, h hf⟩ ∈ R') {p : LocalPresentation k K} {p' : LocalPresentation k K'} (hp : InducesPresentation R₀ ρ p p')
    (hu : IsUnitIn R₁ p.T) : IsUnitIn R' p'.T := by
  obtain ⟨-, -, ⟨hT, e⟩, -⟩ := hp
  have h1 : ρ ⟨p.T, hT⟩ * ρ ⟨p.T⁻¹, h hu.2.2⟩ = 1 := by
    rw [← map_mul, ← map_one ρ]
    congr 1
    exact Subtype.ext (mul_inv_cancel₀ hu.2.1)
  rw [e]
  refine ⟨hR' _ hu.1, left_ne_zero_of_mul_eq_one h1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right h1]
  exact hR' _ hu.2.2
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
