import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.Compositum
universe u
namespace Desingularization.SemistableReduction.LevelSubrings

variable {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem FunctionFieldForm.compositum_fg (L : FunctionFieldForm g K) (L' : DiscretelyValuedSubfield g) :
    letI := (L.baseFieldToCompositum L').toAlgebra; ∃ s : Finset (L.compositum L'), IntermediateField.adjoin kk (s : Set (L.compositum L')) = ⊤ := by
  letI := (L.baseFieldToCompositum L').toAlgebra
  classical
  obtain ⟨sK, hK⟩ := L.fg
  obtain ⟨s, hs⟩ := L'.fin
  obtain ⟨s₀, hs0⟩ := g.fg
  set D : Set K := L.incl '' (sK : Set L.formField) ∪ algebraMap g.Eb K '' ((s : Set g.Eb) ∪ s₀) with hDdef
  have hD : D.Finite := (sK.finite_toSet.image _).union ((s.finite_toSet.union s₀.finite_toSet).image _)
  set T : Set (L.compositum L') := Subtype.val ⁻¹' D with hTdef
  have hT : T.Finite := hD.preimage (Set.injOn_of_injective Subtype.val_injective)
  set C : Subfield K := Subfield.closure (Set.range (fun c : kk => L.incl (algebraMap kk L.formField c)) ∪ D) with hC
  have hs0E : ∀ x ∈ (s₀ : Set g.Eb), x ∈ g.E₀ := fun x hx => by
    rw [hs0]; exact IntermediateField.subset_adjoin _ _ hx
  have hsE : ∀ x ∈ (s : Set g.Eb), x ∈ L'.E := fun x hx => by
    rw [hs]; exact IntermediateField.subset_adjoin _ _ (Or.inr hx)
  have hDF : ∀ x ∈ D, x ∈ L.compositum L' := by
    rintro _ (⟨y, _, rfl⟩ | ⟨x, hx | hx, rfl⟩)
    · exact L.embedding_mem_compositum L' y
    · exact L.algebraMap_mem_compositum L' x (hsE x hx)
    · exact L.algebraMap_mem_compositum L' x (L'.le (hs0E x hx))
  have hkC : ∀ c : kk, algebraMap g.Eb K (algebraMap kk g.Eb c) ∈ C := fun c => by
    rw [← L.compat c]; exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h1 : ∀ y : L.formField, L.incl y ∈ C := by
    intro y
    have hle : (IntermediateField.adjoin kk (sK : Set L.formField)).toSubfield ≤ C.comap L.incl := by
      rw [IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr ?_
      rintro _ (⟨c, rfl⟩ | hy)
      · exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
      · exact Subfield.subset_closure (Or.inr (Or.inl ⟨_, hy, rfl⟩))
    apply hle
    show y ∈ IntermediateField.adjoin kk (sK : Set L.formField)
    rw [hK]; trivial
  have h0 : g.E₀.toSubfield ≤ C.comap (algebraMap g.Eb K) := by
    rw [hs0, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hx)
    · exact hkC c
    · exact Subfield.subset_closure (Or.inr (Or.inr ⟨_, Or.inr hx, rfl⟩))
  have h2 : L'.E.toSubfield ≤ C.comap (algebraMap g.Eb K) := by
    rw [hs, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hx | hx)
    · exact hkC c
    · exact h0 hx
    · exact Subfield.subset_closure (Or.inr (Or.inr ⟨_, Or.inl hx, rfl⟩))
  have hFC : L.compositum L' ≤ C := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨y, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact h1 y
    · exact h2 hx
  refine ⟨hT.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hCA : C ≤ (IntermediateField.adjoin kk T).toSubfield.map (L.compositum L').subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hx)
    · exact ⟨algebraMap kk (L.compositum L') c, IntermediateField.algebraMap_mem _ c, rfl⟩
    · exact ⟨⟨_, hDF _ hx⟩, IntermediateField.subset_adjoin _ _ hx, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hCA (hFC z.2)
  have : y = z := Subtype.ext hyz
  rw [← this]; exact hy

end Desingularization.SemistableReduction.LevelSubrings
