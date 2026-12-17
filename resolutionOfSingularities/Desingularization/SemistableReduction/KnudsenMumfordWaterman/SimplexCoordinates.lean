import Mathlib
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkingSubdivision
import Desingularization.SemistableReduction.KnudsenMumfordWaterman.MarkedPoints

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

theorem simplexCoordsCompatible_of_existsUniqueCoordinates (hExistsUniqueCoordinates : ExistsUniqueCoordinates) (hSimplicesCompatibleWithFaces : SimplicesCompatibleWithFaces) : SimplexCoordsCompatible := by
  intro n r D hD j i hji p hp
  have hinj : Function.Injective (D.X.g j i) := hD.good.inj j i hji
  have hc := simplexCoordsAreCoords_of_existsUniqueCoordinates hExistsUniqueCoordinates n r D hD j p hp
  have himA : ∀ b ∈ (D.s.A j).image (D.X.g j i), b ∈ D.s.A i := fun b hb =>
    ((hD.st.compA j i hji b).mp hb).1
  let β : RatVec (r i) → ℚ := fun b =>
    if b ∈ (D.s.A j).image (D.X.g j i) then D.coords j p (Function.invFun (D.X.g j i) b) else 0
  have hβg : ∀ a ∈ D.s.A j, β (D.X.g j i a) = D.coords j p a := fun a ha => by
    simp only [β, if_pos (Finset.mem_image_of_mem _ ha), Function.leftInverse_invFun hinj a]
  have hβ0 : ∀ b, b ∉ (D.s.A j).image (D.X.g j i) → β b = 0 := fun b hb => by
    simp only [β, if_neg hb]
  have hfil : (D.s.A i).filter (fun b => 0 < β b) =
      ((D.s.A j).filter (fun a => 0 < D.coords j p a)).image (D.X.g j i) := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨-, hb⟩
      by_cases hbi : b ∈ (D.s.A j).image (D.X.g j i)
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hbi
        exact ⟨a, ⟨ha, by rw [← hβg a ha]; exact hb⟩, rfl⟩
      · rw [hβ0 b hbi] at hb; exact absurd hb (lt_irrefl _)
    · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
      exact ⟨himA _ (Finset.mem_image_of_mem _ ha), by rw [hβg a ha]; exact hpa⟩
  have hcoord : IsCoordinates (D.s.A i) (D.s.w i) (D.X.g j i p) β := by
    refine ⟨fun b => ?_, fun b hb => hβ0 b (fun h => hb (himA b h)), ?_, ?_⟩
    · simp only [β]; split_ifs
      · exact FiniteConeCoordinates.coords_nonneg D j p _
      · exact le_rfl
    · rw [hfil]; exact (hSimplicesCompatibleWithFaces n r D.X D.s hD.good hD.st j i hji).1 _ hc.2.2.1
    · conv_lhs => rw [hc.2.2.2]
      rw [map_sum, ← Finset.sum_subset himA (fun b _ hb => by rw [hβ0 b hb, zero_smul]),
        Finset.sum_image (fun x _ y _ h => hinj h)]
      exact Finset.sum_congr rfl (fun a ha => by rw [map_smul, hβg a ha])
  have he := FiniteConeCoordinates.coords_eq_of_isCoordinates hExistsUniqueCoordinates hD hcoord
  exact ⟨fun a ha => by rw [he, hβg a ha], fun b hb => by rw [he, hβ0 b hb]⟩

end Desingularization.SemistableReduction.RationalConeComplexes
