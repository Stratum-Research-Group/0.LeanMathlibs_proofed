import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.HomogeneousAssociatedGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open IsLocalRing

theorem cotangentClass_mul {R : Type*} [CommRing R] [IsLocalRing R] (c a : R) (ha : a ∈ maximalIdeal R) :
    cotangentClass (c * a) = residue R c • cotangentClass a := by
  have hca : c * a ∈ maximalIdeal R := Ideal.mul_mem_left _ _ ha
  rw [cotangentClass_of_mem hca, cotangentClass_of_mem ha, show residue R c = algebraMap R (ResidueField R) c from rfl,
    algebraMap_smul, ← map_smul]
  rfl

theorem cotangentClass_zero {R : Type*} [CommRing R] [IsLocalRing R] : cotangentClass (0 : R) = 0 := by
  rw [cotangentClass_of_mem (Submodule.zero_mem _)]
  exact map_zero _

theorem eq_span_isHomogeneousElem {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A] {j : ℕ}
    (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜] {P : Ideal A} (hP : P.IsHomogeneous 𝒜) :
    P = Ideal.span {a | a ∈ P ∧ SetLike.IsHomogeneousElem 𝒜 a} := by
  apply le_antisymm
  · obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists 𝒜 P).1 hP
    have hsub : ((↑) '' S : Set A) ⊆ {a | a ∈ P ∧ SetLike.IsHomogeneousElem 𝒜 a} := by
      rintro _ ⟨s, hs, rfl⟩
      exact ⟨hS ▸ Ideal.subset_span ⟨s, hs, rfl⟩, s.2⟩
    calc P = Ideal.span ((↑) '' S) := hS
      _ ≤ _ := Ideal.span_mono hsub
  · exact Ideal.span_le.2 fun a ha => ha.1

theorem exists_extension_span_eq_top_of_span_eq_top {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V] [FiniteDimensional κ V]
    {m : ℕ} (hfr : Module.finrank κ V = m) (P : Fin m → Prop) [DecidablePred P]
    (f : {i // P i} → V) (hf : LinearIndependent κ f) (H : Set V) (hH : Submodule.span κ H = ⊤) :
    ∃ g : {i // ¬ P i} → V, (∀ i, g i ∈ H ∨ g i = 0) ∧
      Submodule.span κ (Set.range f ∪ Set.range g) = ⊤ := by
  classical
  set sV := Set.range f
  have hs : LinearIndepOn κ id sV := (linearIndepOn_id_range_iff hf.injective).2 hf
  obtain ⟨b, hbt, hsb, hspan, hbli⟩ := exists_linearIndepOn_extension hs (Set.subset_union_left (t := H))
  have hbtop : Submodule.span κ b = ⊤ := by
    rw [eq_top_iff, ← hH, Submodule.span_le]
    intro y hy
    have := hspan ⟨y, Or.inr hy, rfl⟩
    simpa using this
  have hbli' : LinearIndependent κ (fun y : b => (y : V)) := hbli
  have hbfin : b.Finite := hbli'.setFinite
  have hbcard : Nat.card b ≤ m := by
    have : Fintype b := hbfin.fintype
    rw [Nat.card_eq_fintype_card, ← hfr]
    exact hbli'.fintype_card_le_finrank
  set D := b \ sV
  have hDcard : Nat.card D + Nat.card sV = Nat.card b := by
    simp only [Nat.card_coe_set_eq]
    exact Set.ncard_sdiff_add_ncard_of_subset hsb hbfin
  have hsVcard : Nat.card sV = Nat.card {i // P i} := Nat.card_range_of_injective hf.injective
  have hPcard : Nat.card {i // P i} + Nat.card {i // ¬ P i} = m := by
    simp only [Nat.card_eq_fintype_card]
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
    have := Fintype.card_subtype_le P
    rw [Fintype.card_fin] at this
    omega
  have hle : Nat.card D ≤ Nat.card {i // ¬ P i} := by omega
  have : Finite D := (hbfin.subset Set.sdiff_subset).to_subtype
  have : Fintype D := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hle
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  let g : {i // ¬ P i} → V := fun i => if h : ∃ d : D, e d = i then ((Classical.choose h : D) : V) else 0
  refine ⟨g, fun i => ?_, ?_⟩
  · by_cases h : ∃ d : D, e d = i
    · left
      simp only [g, dif_pos h]
      have hd := (Classical.choose h).2
      rcases hbt hd.1 with h1 | h1
      · exact absurd h1 hd.2
      · exact h1
    · right
      simp only [g, dif_neg h]
  · rw [eq_top_iff, ← hbtop, Submodule.span_le]
    intro y hy
    apply Submodule.subset_span
    by_cases hys : y ∈ sV
    · exact Or.inl hys
    · right
      let d : D := ⟨y, hy, hys⟩
      refine ⟨e d, ?_⟩
      have h : ∃ d' : D, e d' = e d := ⟨d, rfl⟩
      simp only [g, dif_pos h]
      have := e.injective (Classical.choose_spec h)
      rw [this]

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
