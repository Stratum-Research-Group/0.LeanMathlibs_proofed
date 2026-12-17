import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.Ideal
namespace Desingularization.FunctorialResolution.JetTubes.AwayCovers

variable {R : Type*} [CommRing R]

lemma exists_not_mem_of_span_sup_eq_top {T : R} {s : Set R} (h : Ideal.span s ⊔ Ideal.span {T} = ⊤) (𝔭 : Ideal R) [𝔭.IsPrime]
    (hT : T ∈ 𝔭) : ∃ x ∈ s, x ∉ 𝔭 := by
  by_contra hc
  push Not at hc
  have h1 : Ideal.span s ≤ 𝔭 := Ideal.span_le.mpr hc
  have h2 : Ideal.span {T} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hT
  have h3 : Ideal.span s ⊔ Ideal.span {T} ≤ 𝔭 := sup_le h1 h2
  rw [h, top_le_iff] at h3
  exact (Ideal.IsPrime.ne_top ‹𝔭.IsPrime›) h3

lemma span_sup_eq_top_of_maximal {T : R} {s : Set R}
    (h : ∀ 𝔪 : Ideal R, 𝔪.IsMaximal → T ∈ 𝔪 → ∃ x ∈ s, x ∉ 𝔪) : Ideal.span s ⊔ Ideal.span {T} = ⊤ := by
  by_contra hne
  obtain ⟨𝔪, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  have hT : T ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton T)))
  obtain ⟨x, hxs, hx⟩ := h 𝔪 hm hT
  exact hx (hle (Ideal.mem_sup_left (Ideal.subset_span hxs)))

lemma exists_not_mem_of_pow_mem {u T : R} {β : Type*} (x : β → R)
    (hx : ∃ n : ℕ, u ^ n ∈ Ideal.span (Set.range x) ⊔ Ideal.span {T})
    (𝔭 : Ideal R) [h𝔭 : 𝔭.IsPrime] (hT : T ∈ 𝔭) (hu : u ∉ 𝔭) : ∃ j, x j ∉ 𝔭 := by
  obtain ⟨n, hn⟩ := hx
  by_contra hc
  push Not at hc
  have h1 : Ideal.span (Set.range x) ≤ 𝔭 := Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hc j)
  have h2 : Ideal.span {T} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hT
  exact hu (h𝔭.mem_of_pow_mem n (sup_le h1 h2 hn))

theorem span_sup_eq_top_refine {α : Type*} {β : α → Type*} (T : R) (u : α → R)
    (hu : Ideal.span (Set.range u) ⊔ Ideal.span {T} = ⊤) (x : ∀ a, β a → R)
    (hx : ∀ a, ∃ n : ℕ, u a ^ n ∈ Ideal.span (Set.range (x a)) ⊔ Ideal.span {T}) :
    Ideal.span (Set.range (fun i : Σ a, β a => u i.1 * x i.1 i.2)) ⊔ Ideal.span {T} = ⊤ := by
  apply span_sup_eq_top_of_maximal
  intro 𝔪 hm hT
  have := hm.isPrime
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := exists_not_mem_of_span_sup_eq_top hu 𝔪 hT
  obtain ⟨j, hj⟩ := exists_not_mem_of_pow_mem (x a) (hx a) 𝔪 hT ha
  exact ⟨u a * x a j, ⟨⟨a, j⟩, rfl⟩, fun hmem => (hm.isPrime.mem_or_mem hmem).elim ha hj⟩

lemma span_sup_eq_top_reindex {ι κ : Type*} (e : κ ≃ ι) (s : ι → R) (T : R)
    (h : Ideal.span (Set.range s) ⊔ Ideal.span {T} = ⊤) : Ideal.span (Set.range (s ∘ e)) ⊔ Ideal.span {T} = ⊤ := by
  rwa [e.surjective.range_comp]

end Desingularization.FunctorialResolution.JetTubes.AwayCovers
