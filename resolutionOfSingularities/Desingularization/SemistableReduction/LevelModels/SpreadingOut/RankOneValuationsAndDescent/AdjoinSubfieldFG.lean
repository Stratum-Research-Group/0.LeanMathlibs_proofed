import Desingularization.SemistableReduction.LevelModels.SpreadingOut.RankOneValuationsAndDescent.AdjoinSubfield
universe u
namespace Desingularization.SemistableReduction.LevelSubrings
variable {kk : Type u} [Field kk]
theorem adjoinSubfield_fg {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] (L : DiscretelyValuedSubfield g) {n : ℕ} (x : Fin n → K) :
    letI := (baseFieldToAdjoin L x).toAlgebra; ∃ s : Finset (adjoinSubfield L x), IntermediateField.adjoin kk (s : Set (adjoinSubfield L x)) = ⊤ := by
  letI := (baseFieldToAdjoin L x).toAlgebra
  classical
  obtain ⟨s, hs⟩ := L.fin
  obtain ⟨s₀, hs0⟩ := g.fg
  set D : Set K := Set.range x ∪ algebraMap g.Eb K '' ((s : Set g.Eb) ∪ s₀) with hDdef
  have hD : D.Finite := (Set.finite_range x).union ((s.finite_toSet.union s₀.finite_toSet).image _)
  set T : Set (adjoinSubfield L x) := Subtype.val ⁻¹' D with hTdef
  have hT : T.Finite := hD.preimage (Set.injOn_of_injective Subtype.val_injective)
  set C : Subfield K := Subfield.closure (Set.range (fun c : kk => algebraMap g.Eb K (algebraMap kk g.Eb c)) ∪ D) with hC
  have hs0E : ∀ z ∈ (s₀ : Set g.Eb), z ∈ g.E₀ := fun z hz => by
    rw [hs0]; exact IntermediateField.subset_adjoin _ _ hz
  have hsE : ∀ z ∈ (s : Set g.Eb), z ∈ L.E := fun z hz => by
    rw [hs]; exact IntermediateField.subset_adjoin _ _ (Or.inr hz)
  have hDF : ∀ z ∈ D, z ∈ adjoinSubfield L x := by
    rintro _ (⟨i, rfl⟩ | ⟨z, hz | hz, rfl⟩)
    · exact Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨z, hsE z hz, rfl⟩)
    · exact Subfield.subset_closure (Or.inl ⟨z, L.le (hs0E z hz), rfl⟩)
  have hkC : ∀ c : kk, algebraMap g.Eb K (algebraMap kk g.Eb c) ∈ C := fun c =>
    Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
  have h0 : g.E₀.toSubfield ≤ C.comap (algebraMap g.Eb K) := by
    rw [hs0, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hz)
    · exact hkC c
    · exact Subfield.subset_closure (Or.inr (Or.inr ⟨_, Or.inr hz, rfl⟩))
  have h2 : L.E.toSubfield ≤ C.comap (algebraMap g.Eb K) := by
    rw [hs, IntermediateField.adjoin_toSubfield]
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hz | hz)
    · exact hkC c
    · exact h0 hz
    · exact Subfield.subset_closure (Or.inr (Or.inr ⟨_, Or.inl hz, rfl⟩))
  have hFC : adjoinSubfield L x ≤ C := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨z, hz, rfl⟩ | ⟨i, rfl⟩)
    · exact h2 hz
    · exact Subfield.subset_closure (Or.inr (Or.inl ⟨i, rfl⟩))
  refine ⟨hT.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have hCA : C ≤ (IntermediateField.adjoin kk T).toSubfield.map (adjoinSubfield L x).subtype := by
    refine Subfield.closure_le.mpr ?_
    rintro _ (⟨c, rfl⟩ | hz)
    · exact ⟨algebraMap kk (adjoinSubfield L x) c, IntermediateField.algebraMap_mem _ c, rfl⟩
    · exact ⟨⟨_, hDF _ hz⟩, IntermediateField.subset_adjoin _ _ hz, rfl⟩
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨y, hy, hyz⟩ := hCA (hFC z.2)
  have : y = z := Subtype.ext hyz
  rw [← this]; exact hy
end Desingularization.SemistableReduction.LevelSubrings
