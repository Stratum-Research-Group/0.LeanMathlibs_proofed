import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.SimplexCoordinates
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPointDecomposition

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem markedPointDecompositionCompatible (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (hMemConeIffSupportSubset : MemConeIffSupportSubset) (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) : MarkedPointDecompositionCompatible := by
  intro n r D hD j i hji p hp
  have hinj : Function.Injective (D.X.g j i) := hD.good.inj j i hji
  have hcc := simplexCoordsCompatible_of_existsUniqueCoordinates hExistsUniqueCoordinates hSimplicesCompatibleWithFaces n r D hD j i hji
  have himA : ∀ b ∈ (D.s.A j).image (D.X.g j i), b ∈ D.s.A i := fun b hb =>
    ((hD.st.compA j i hji b).mp hb).1
  have hc := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD j p hp
  have hρ : D.s.IsSimplex j (D.support j p) := hc.2.2.1
  have hpρ : p ∈ finiteCone (D.support j p) := (hMemConeIffSupportSubset _ _ _ _ _ _ (hD.simp j) hc hρ).mpr (fun v hv =>
    Finset.mem_filter.mpr ⟨by by_contra h; rw [hc.2.1 v h] at hv; exact lt_irrefl _ hv, hv⟩)
  have hρ' : D.s.IsSimplex i ((D.support j p).image (D.X.g j i)) :=
    (hSimplicesCompatibleWithFaces n r D.X D.s hD.good hD.st j i hji).1 _ hρ
  have hgp : D.X.g j i p ∈ finiteCone ((D.support j p).image (D.X.g j i)) :=
    FiniteConeCoordinates.map_mem_finiteCone_image _ hinj _ hpρ
  have hDecompOnSimplexI := markedPointDecompositionOnSimplex hExistsUniqueCoordinates hMemConeIffSupportSubset n r D hD i _ hρ' _ hgp
  have hmu : D.markedPoint i ((D.support j p).image (D.X.g j i)) = D.X.g j i (D.markedPoint j (D.support j p)) :=
    markedPointMapFace_of_simplicesCompatibleWithFaces hSimplicesCompatibleWithFaces n r D.X D.s D.M hD.good hD.st hD.simp hD.mark j i hji _ hρ
  have hμσ : D.markedPoint j (D.support j p) ∈ D.X.cellCone j := FiniteConeCoordinates.mem_cellCone_of_mem_finiteCone_simplex hD hρ (FiniteConeCoordinates.markedPoint_mem_finiteCone D j _)
  have hsupp : ∀ q ∈ D.X.cellCone j, D.support i (D.X.g j i q) = (D.support j q).image (D.X.g j i) := by
    intro q hq
    ext b
    simp only [SubdivisionStepData.support, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hb, hpb⟩
      by_cases hbi : b ∈ (D.s.A j).image (D.X.g j i)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbi
        exact ⟨a, ⟨ha, by rw [← (hcc q hq).1 a ha]; exact hpb⟩, rfl⟩
      · rw [(hcc q hq).2 b hbi] at hpb; exact absurd hpb (lt_irrefl _)
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨himA _ (Finset.mem_image_of_mem _ ha), by rw [(hcc q hq).1 a ha]; exact hpa⟩
  have hxo : D.markedCoeffOn i ((D.support j p).image (D.X.g j i)) (D.X.g j i p) = D.markedCoeffOn j (D.support j p) p := by
    unfold SubdivisionStepData.markedCoeffOn
    rw [hmu, hsupp _ hμσ]
    by_cases hne : (D.support j (D.markedPoint j (D.support j p))).Nonempty
    · rw [dif_pos (hne.image _), dif_pos hne, Finset.inf'_image]
      refine Finset.inf'_congr _ rfl (fun a ha => ?_)
      have haA : a ∈ D.s.A j := (Finset.mem_filter.mp ha).1
      simp only [Function.comp_apply, (hcc p hp).1 a haA, (hcc _ hμσ).1 a haA]
    · rw [dif_neg (fun h => hne (Finset.image_nonempty.mp h)), dif_neg hne]
  have hxx : D.markedCoeff i (D.X.g j i p) = D.markedCoeff j p := hDecompOnSimplexI.1.trans hxo
  have hyi := hDecompOnSimplexI.2.2.2.1
  have hyg : ∀ a ∈ D.s.A j, D.residualCoeff i (D.X.g j i p) (D.X.g j i a) = D.residualCoeff j p a := by
    intro a ha
    rw [hyi, hxx, hmu, (hcc p hp).1 a ha, (hcc _ hμσ).1 a ha]
    rfl
  have hy0 : ∀ b, b ∉ (D.s.A j).image (D.X.g j i) → D.residualCoeff i (D.X.g j i p) b = 0 := by
    intro b hb
    rw [hyi, hmu, (hcc p hp).2 b hb, (hcc _ hμσ).2 b hb]; ring
  refine ⟨hxx, hyg, hy0, fun t => ?_, ?_⟩
  · unfold SubdivisionStepData.partialSum
    have hsub : ((D.s.A j).filter (fun a => D.ν j a ≤ t)).image (D.X.g j i) ⊆
        (D.s.A i).filter (fun a => D.ν i a ≤ t) := by
      intro b hb
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
      have ha' := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨himA _ (Finset.mem_image_of_mem _ ha'.1),
        by rw [hD.compatibleTransition j i hji a ha'.1]; exact ha'.2⟩
    rw [← Finset.sum_subset hsub (fun b hb hbn => ?_), Finset.sum_image (fun x _ y _ h => hinj h)]
    · exact Finset.sum_congr rfl (fun a ha => hyg a (Finset.mem_filter.mp ha).1)
    · apply hy0
      intro hbi
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbi
      apply hbn
      refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨ha, ?_⟩)
      rw [← hD.compatibleTransition j i hji a ha]; exact (Finset.mem_filter.mp hb).2
  · unfold SubdivisionStepData.weightOfCoords
    rw [← Finset.sum_subset himA (fun b _ hb => by rw [(hcc p hp).2 b hb, zero_mul]),
      Finset.sum_image (fun x _ y _ h => hinj h)]
    exact Finset.sum_congr rfl (fun a ha => by rw [(hcc p hp).1 a ha, hD.st.compw j i hji a ha])

end Desingularization.SemistableReduction.RationalConeComplexes
