import Mathlib
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
open IsLocalRing Module

theorem span_eq_maximalIdeal_iff_span_cotangent_eq_top {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (S : Set R)
    (hS : S ⊆ maximalIdeal R) : Ideal.span S = maximalIdeal R ↔
      Submodule.span (ResidueField R) ((maximalIdeal R).toCotangent '' {z : maximalIdeal R | (z : R) ∈ S}) = ⊤ := by
  rw [CotangentSpace.span_image_eq_top_iff]
  have himg : ((maximalIdeal R).subtype '' {z : maximalIdeal R | (z : R) ∈ S}) = S := by
    ext x; constructor
    · rintro ⟨z, hz, rfl⟩; exact hz
    · intro hx; exact ⟨⟨x, hS hx⟩, hx, rfl⟩
  constructor
  · intro h
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype]
    exact h
  · intro h
    have := congrArg (Submodule.map (maximalIdeal R).subtype) h
    rw [Submodule.map_span, himg, Submodule.map_top, Submodule.range_subtype] at this
    exact this

theorem exists_span_union_eq_maximalIdeal_of_mem_generators {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M H : Set R) {c : ℕ} (y : Fin c → R) (hM : M ⊆ maximalIdeal R) (hH : H ⊆ maximalIdeal R)
    (hy : ∀ i, y i ∈ maximalIdeal R)
    (h1 : Ideal.span (M ∪ Set.range y) = maximalIdeal R) (h2 : Ideal.span H = maximalIdeal R) :
    ∃ y' : Fin c → R, (∀ i, y' i ∈ H ∨ y' i = 0) ∧ Ideal.span (M ∪ Set.range y') = maximalIdeal R := by
  classical
  set m := maximalIdeal R with hm
  set κ := ResidueField R
  set φ := m.toCotangent
  set Mz : Set m := {z : m | (z : R) ∈ M}
  set W : Submodule κ (CotangentSpace R) := Submodule.span κ (φ '' Mz)
  set yz : Fin c → m := fun i => ⟨y i, hy i⟩
  have hyM : M ∪ Set.range y ⊆ m := Set.union_subset hM (Set.range_subset_iff.2 hy)
  have hV := (span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hyM).1 h1
  have hset : {z : m | (z : R) ∈ M ∪ Set.range y} = Mz ∪ Set.range yz := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_range, Mz, yz]
    constructor
    · rintro (h | ⟨i, hi⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, Subtype.ext hi⟩
    · rintro (h | ⟨i, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i, rfl⟩
  rw [hset, Set.image_union, Submodule.span_union, ← Set.range_comp] at hV
  set b : Fin c → CotangentSpace R ⧸ W := fun i => W.mkQ (φ (yz i))
  have hb : Submodule.span κ (Set.range b) = ⊤ := by
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (Set.range (φ ∘ yz)))).2 hV
    rw [Submodule.map_span, ← Set.range_comp] at this
    exact this
  have hfin : Module.Finite κ (CotangentSpace R ⧸ W) := by
    have : Module.Finite κ (Submodule.span κ (Set.range b)) := Module.Finite.span_of_finite κ (Set.finite_range b)
    rw [hb] at this
    exact Module.Finite.equiv (LinearEquiv.ofTop (⊤ : Submodule κ _) rfl)
  have hrank : finrank κ (CotangentSpace R ⧸ W) ≤ c := by
    have := finrank_range_le_card (R := κ) b
    rw [Set.finrank, hb, finrank_top] at this
    simpa using this
  set Hz : Set m := {z : m | (z : R) ∈ H}
  have hVH := (span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hH).1 h2
  set t : Set (CotangentSpace R ⧸ W) := W.mkQ '' (φ '' Hz)
  have ht : Submodule.span κ t = ⊤ := by
    have h3 : W ⊔ Submodule.span κ (φ '' Hz) = ⊤ := by rw [hVH]; exact sup_top_eq _
    have := (Submodule.map_mkQ_eq_top (p := W) (p' := Submodule.span κ (φ '' Hz))).2 h3
    rw [Submodule.map_span] at this
    exact this
  obtain ⟨bs, hbst, hbsspan, hli⟩ := exists_linearIndependent κ t
  have hbsfin : bs.Finite := hli.set_finite_of_isNoetherian
  lift bs to Finset (CotangentSpace R ⧸ W) using hbsfin
  have hcard : bs.card ≤ c := (hli.finset_card_le_finrank).trans hrank
  have hch : ∀ z ∈ bs, ∃ h : m, (h : R) ∈ H ∧ W.mkQ (φ h) = z := by
    intro z hz
    obtain ⟨w, ⟨h, hh, rfl⟩, rfl⟩ := hbst hz
    exact ⟨h, hh, rfl⟩
  choose! g hgH hgz using hch
  set n := bs.card
  set e := bs.equivFin
  set y' : Fin c → R := fun i => if hi : (i : ℕ) < n then ((g (e.symm ⟨i, hi⟩ : CotangentSpace R ⧸ W)) : R) else 0
  have hy'H : ∀ i, y' i ∈ H ∨ y' i = 0 := by
    intro i
    by_cases hi : (i : ℕ) < n
    · left; simp only [y', dif_pos hi]; exact hgH _ (e.symm ⟨i, hi⟩).2
    · right; simp only [y', dif_neg hi]
  refine ⟨y', hy'H, ?_⟩
  have hy'm : M ∪ Set.range y' ⊆ m := by
    refine Set.union_subset hM (Set.range_subset_iff.2 fun i => ?_)
    rcases hy'H i with h | h
    · exact hH h
    · rw [h]; exact m.zero_mem
  rw [span_eq_maximalIdeal_iff_span_cotangent_eq_top _ hy'm]
  set S := Submodule.span κ (φ '' {z : m | (z : R) ∈ M ∪ Set.range y'})
  have hWS : W ≤ S := Submodule.span_mono (Set.image_mono fun z hz => Or.inl hz)
  have hbS : (bs : Set (CotangentSpace R ⧸ W)) ⊆ Submodule.map W.mkQ S := by
    intro z hz
    have hi : ((e ⟨z, hz⟩ : Fin n) : ℕ) < c := lt_of_lt_of_le (e ⟨z, hz⟩).2 hcard
    refine ⟨φ (g z), Submodule.subset_span ⟨g z, Or.inr ⟨⟨_, hi⟩, ?_⟩, rfl⟩, hgz z hz⟩
    simp only [y', Fin.eta, Equiv.symm_apply_apply]
    rw [dif_pos (e ⟨z, hz⟩).2]
  have hmap : Submodule.map W.mkQ S = ⊤ := by
    rw [eq_top_iff, ← ht, ← hbsspan]
    exact Submodule.span_le.2 hbS
  have := (Submodule.map_mkQ_eq_top (p := W) (p' := S)).1 hmap
  rwa [sup_eq_right.2 hWS] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsHomogeneousLogCoord
