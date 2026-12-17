import Mathlib

namespace LargeCharacteristic

private theorem monomialIdealChains_sublistForall₂_mem {α : Type*} {r : α → α → Prop} {l₁ l₂ : List α}
    (h : List.SublistForall₂ r l₁ l₂) {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, r a b := by
  revert ha
  induction h with
  | nil => intro ha; simp at ha
  | cons hab _ ih =>
    intro ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, by simp, hab⟩
    · obtain ⟨b, hb, h⟩ := ih ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h⟩
  | cons_right _ ih =>
    intro ha
    obtain ⟨b, hb, h⟩ := ih ha
    exact ⟨b, List.mem_cons_of_mem _ hb, h⟩

private theorem monomialIdealChains_compl_eq_biUnion {σ : Type*} [Fintype σ] (U : Set (σ →₀ ℕ))
    (hU : IsUpperSet U) :
    ∃ A : Finset (σ → ℕ∞), Uᶜ = ⋃ a ∈ A, {b : σ →₀ ℕ | ∀ s, (b s : ℕ∞) < a s} := by
  classical
  set G : Set (σ →₀ ℕ) := {b | Minimal (· ∈ U) b} with hGdef
  have hGfin : G.Finite := by
    apply WellQuasiOrderedLE.finite_of_isAntichain
    intro x hx y hy hxy hle
    exact hxy (le_antisymm hle (hy.2 hx.1 hle))
  have hgen : ∀ b, b ∈ U ↔ ∃ g ∈ G, g ≤ b := by
    intro b
    constructor
    · intro hb
      obtain ⟨g, hgb, hg⟩ := exists_minimal_le_of_wellFoundedLT (· ∈ U) b hb
      exact ⟨g, hg, hgb⟩
    · rintro ⟨g, hg, hgb⟩
      exact hU hgb hg.1
  let Gs := hGfin.toFinset
  let a : (Gs → σ) → σ → ℕ∞ := fun f s =>
    (Finset.univ.filter (fun g : Gs => f g = s)).inf (fun g => (((g : σ →₀ ℕ) s : ℕ) : ℕ∞))
  refine ⟨Finset.univ.image a, ?_⟩
  ext b
  simp only [Set.mem_compl_iff, hgen, not_exists, not_and, Set.mem_iUnion, Finset.mem_image,
    Finset.mem_univ, true_and, Set.mem_ofPred_eq, exists_prop]
  constructor
  · intro h
    have hex : ∀ g : Gs, ∃ s, b s < (g : σ →₀ ℕ) s := by
      intro g
      have hng := h g (hGfin.mem_toFinset.1 g.2)
      by_contra hc
      push Not at hc
      exact hng (Finsupp.le_def.2 hc)
    choose f hf using hex
    refine ⟨a f, ⟨f, rfl⟩, fun s => ?_⟩
    rw [Finset.lt_inf_iff (ENat.natCast_lt_top _)]
    intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    subst hg
    exact_mod_cast hf g
  · rintro ⟨_, ⟨f, rfl⟩, hb⟩ g hg hgb
    let g' : Gs := ⟨g, hGfin.mem_toFinset.2 hg⟩
    have h1 := hb (f g')
    rw [Finset.lt_inf_iff (ENat.natCast_lt_top _)] at h1
    have h2 : ((b (f g') : ℕ) : ℕ∞) < ((g (f g') : ℕ) : ℕ∞) := h1 g' (by simp)
    have h3 : g (f g') ≤ b (f g') := Finsupp.le_def.1 hgb (f g')
    exact absurd (by exact_mod_cast h2 : b (f g') < g (f g')) (not_lt.2 h3)

theorem upperSet_exists_antitone_subseq {σ : Type*} [Finite σ] (U : ℕ → Set (σ →₀ ℕ))
    (hU : ∀ i, IsUpperSet (U i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, i ≤ j → U (φ j) ⊆ U (φ i) := by
  classical
  have := Fintype.ofFinite σ
  choose A hA using fun i => monomialIdealChains_compl_eq_biUnion (U i) (hU i)
  let l : ℕ → List (σ → ℕ∞) := fun i => (A i).toList
  have hpwo := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (α := σ → ℕ∞) (· ≤ ·)
    (s := Set.univ)
    (Set.partiallyWellOrderedOn_of_wellQuasiOrdered
      (inferInstance : WellQuasiOrderedLE (σ → ℕ∞)).wqo _)
  have : IsPreorder (List (σ → ℕ∞)) (List.SublistForall₂ (· ≤ ·)) := {}
  obtain ⟨g, hg⟩ := hpwo.exists_monotone_subseq (f := l) (fun n x _ => Set.mem_univ x)
  refine ⟨g, g.strictMono, fun i j hij => ?_⟩
  have hsub := hg i j hij
  have hc : (U (g i))ᶜ ⊆ (U (g j))ᶜ := by
    rw [hA, hA]
    intro b hb
    simp only [Set.mem_iUnion, exists_prop] at hb ⊢
    obtain ⟨a, ha, hba⟩ := hb
    obtain ⟨a', ha', hle⟩ := monomialIdealChains_sublistForall₂_mem hsub (Finset.mem_toList.2 ha)
    exact ⟨a', Finset.mem_toList.1 ha', fun s => (hba s).trans_le (hle s)⟩
  exact Set.compl_subset_compl.1 hc

end LargeCharacteristic
