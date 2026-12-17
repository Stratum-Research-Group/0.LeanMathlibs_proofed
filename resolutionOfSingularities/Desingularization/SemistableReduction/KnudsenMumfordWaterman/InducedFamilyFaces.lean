import Mathlib
import Desingularization.SemistableReduction.StrictSemistability.KnudsenMumfordWaterman
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.ConeComplexes
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.FiniteConeMembership
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IntegerSpan
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.SpanImages
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedSubsets

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem mem_lattice_cellCone_ne_zero_of_mem_inducedFamily (hBR : ExistsUniqueBoxRepresentative) {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible) {M' : CellFamily n r}
    (hM' : IsCompatibleBoxSelection D.X D.s M') :
    ∀ i, ∀ p ∈ D.inducedFamily M' i, p ∈ D.X.lattice i (D.e * D.s.c) ∧ p ∈ D.X.cellCone i ∧ p ≠ 0 := by
  rintro i m' ⟨hN, ω, m, hω, -, hmM, hmbox, hcone, hdiff⟩
  refine ⟨hN, ?_, ?_⟩
  · rw [← hD.st.gen i]
    exact mem_finiteCone_of_subset hω.1 hcone
  · rintro rfl
    have hind : IsLinearIndep ω := hD.simp i ω hω
    have hm0 := (hM'.mem i m hmM).2.2
    obtain ⟨q, _, huniq⟩ := hBR _ ω m hind (mem_ratSpan_of_mem_halfOpenBox hmbox)
    have e1 := huniq m ⟨hmbox, by simp⟩
    have e2 := huniq 0 ⟨⟨0, fun _ => ⟨le_rfl, one_pos⟩, by simp⟩, by
      simpa using (intSpan ω).neg_mem hdiff⟩
    exact hm0 (e1.trans e2.symm)

theorem image_inducedFamily_subset_inter_faceCone (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) (hMarkedPointMapFace : MarkedPointMapFace) {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r} (hD : D.IsAdmissible)
    {M' : CellFamily n r} (hM' : IsCompatibleBoxSelection D.X D.s M') {j i : Fin n} (hji : D.X.le j i) :
    D.X.g j i '' D.inducedFamily M' j ⊆ D.inducedFamily M' i ∩ D.X.faceCone j i := by
  have hX := hD.good
  have hs := hD.st
  have hinj := hX.inj j i hji
  rintro _ ⟨m', ⟨hN, ω, m, hω, hfree, hmM, hmbox, hcone, hdiff⟩, rfl⟩
  have hσ : m' ∈ D.X.cellCone j := by
    rw [← hs.gen j]
    exact mem_finiteCone_of_subset hω.1 hcone
  obtain ⟨hint, k, hk⟩ := hN
  refine ⟨⟨⟨hX.gint j i hji m' hint, k, ?_⟩, ω.image (D.X.g j i), D.X.g j i m,
    (hSimplicesCompatibleWithFaces n r D.X D.s hX hs j i hji).1 ω hω, ?_, ?_, map_mem_halfOpenBox_image _ hinj ω hmbox,
    map_mem_finiteCone_image _ hinj ω hcone, ?_⟩, ⟨m', hσ, rfl⟩⟩
  · rw [hX.hl j i hji m' (mem_ratSpan_of_mem_finiteCone_of_finset hσ), hk]
  · rw [not_marks_iff_markedPointOf_eq_zero hD.mark, hMarkedPointMapFace n r D.X D.s D.M hX hs hD.simp hD.mark j i hji ω hω,
      (not_marks_iff_markedPointOf_eq_zero hD.mark j ω).1 hfree, map_zero]
  · have h2 : D.X.g j i m ∈ D.X.g j i '' M' j := ⟨m, hmM, rfl⟩
    rw [hM'.comp j i hji] at h2
    exact h2.1
  · rw [← map_sub]
    exact map_mem_intSpan_image _ hinj ω hdiff

open Classical in
theorem inducedFamily_inter_faceCone_subset_image (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) (hMarkedPointOfSubset : MarkedPointOfSubset) (hMarkedPointMapFace : MarkedPointMapFace) {n : ℕ} {r : Fin n → ℕ} {D : SubdivisionStepData n r}
    (hD : D.IsAdmissible) {M' : CellFamily n r} (hM' : IsCompatibleBoxSelection D.X D.s M') {j i : Fin n} (hji : D.X.le j i) :
    D.inducedFamily M' i ∩ D.X.faceCone j i ⊆ D.X.g j i '' D.inducedFamily M' j := by
  have hX := hD.good
  have hs := hD.st
  have hinj := hX.inj j i hji
  rintro _ ⟨⟨hN, ω, m, hω, hfree, hmM, hmbox, hcone, hdiff⟩, ⟨q, hqσ, rfl⟩⟩
  have hωσ : ∀ v ∈ ω, v ∈ D.X.cellCone i := fun v hv => (hs.mem i v (hω.1 hv)).2.1
  have hgqσ : D.X.g j i q ∈ D.X.cellCone i := by
    rw [← hs.gen i]
    exact mem_finiteCone_of_subset hω.1 hcone
  have hcone₀ := mem_finiteCone_filter_faceCone hX hji hωσ hcone hgqσ ⟨q, hqσ, rfl⟩
  have hsub : ω.filter (fun v => v ∈ D.X.faceCone j i) ⊆ ω := Finset.filter_subset _ _
  obtain ⟨hbox₀, hdiff₀⟩ := mem_halfOpenBox_and_mem_intSpan_of_subset (hD.simp i ω hω) hsub hmbox hcone₀ hdiff
  obtain ⟨hω₀, hfree₀⟩ := isSimplex_and_not_marks_of_subset hMarkedPointOfSubset hX hs hD.simp hD.mark hω hfree hsub
  obtain ⟨ω', hω', himg⟩ := (hSimplicesCompatibleWithFaces n r D.X D.s hX hs j i hji).2 _ hω₀
    (fun v hv => (Finset.mem_filter.1 hv).2)
  rw [← himg] at hbox₀ hcone₀ hdiff₀ hfree₀
  obtain ⟨m₀, hm₀box, rfl⟩ := exists_mem_halfOpenBox_of_mem_image _ hinj ω' hbox₀
  obtain ⟨q', hq'cone, hq'q⟩ := exists_mem_finiteCone_of_mem_image _ hinj ω' hcone₀
  obtain rfl : q' = q := hinj hq'q
  have hm₀σ : m₀ ∈ D.X.cellCone j := by
    rw [← hs.gen j]
    exact mem_finiteCone_of_subset hω'.1 (mem_finiteCone_of_mem_halfOpenBox hm₀box)
  have hm₀M : m₀ ∈ M' j := by
    have h2 : D.X.g j i m₀ ∈ M' i ∩ D.X.faceCone j i := ⟨hmM, ⟨m₀, hm₀σ, rfl⟩⟩
    rw [← hM'.comp j i hji] at h2
    obtain ⟨m₁, hm₁, he⟩ := h2
    rwa [← hinj he]
  rw [← map_sub] at hdiff₀
  obtain ⟨d, hd, hde⟩ := exists_mem_intSpan_of_mem_image _ hinj ω' hdiff₀
  obtain rfl : d = q' - m₀ := hinj hde
  obtain ⟨hint, k, hk⟩ := hN
  refine ⟨q', ⟨⟨hX.isIntegralOfIntegralTransition j i hji q' hqσ hint, k, ?_⟩, ω', m₀, hω', ?_, hm₀M, hm₀box, hq'cone, hd⟩, rfl⟩
  · rw [← hX.hl j i hji q' (mem_ratSpan_of_mem_finiteCone_of_finset hqσ), hk]
  · rw [not_marks_iff_markedPointOf_eq_zero hD.mark]
    have h3 := hMarkedPointMapFace n r D.X D.s D.M hX hs hD.simp hD.mark j i hji ω' hω'
    rw [(not_marks_iff_markedPointOf_eq_zero hD.mark i _).1 hfree₀] at h3
    exact hinj (h3.symm.trans (map_zero _).symm)

end Desingularization.SemistableReduction.RationalConeComplexes
