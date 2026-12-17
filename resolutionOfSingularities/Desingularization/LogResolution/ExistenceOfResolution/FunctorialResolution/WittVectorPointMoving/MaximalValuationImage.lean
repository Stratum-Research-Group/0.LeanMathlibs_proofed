import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.AffineWholeSpace
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.ChartIndependence
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MaximalValuationImage
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.mem_specIdealSheaf_top_iff {R : Type u} [CommRing R] (I : Ideal R) (x : R) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv x ∈ (_root_.Desingularization.Blowup.specIdealSheaf I).ideal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PowerSeriesQuotientCartier.topAffineOpen R) ↔ x ∈ I := by
  have h := _root_.Desingularization.Blowup.specIdealSheaf_ideal_top I
  change (Scheme.ΓSpecIso (CommRingCat.of R)).inv x ∈
    (_root_.Desingularization.Blowup.specIdealSheaf I).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of R))⟩ ↔ x ∈ I
  rw [h]
  constructor
  · intro hx
    have hle : Ideal.map (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom I ≤
        Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom I := by
      rw [Ideal.map_le_iff_le_comap, Ideal.comap_comap, ← CommRingCat.hom_comp, Iso.inv_hom_id,
        CommRingCat.hom_id, Ideal.comap_id]
    have hmem := hle hx
    rw [Ideal.mem_comap] at hmem
    have e : (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv x) = x := by
      show ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫
        (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom x = x
      rw [Iso.inv_hom_id]
      rfl
    rwa [e] at hmem
  · intro hx
    exact Ideal.mem_map_of_mem _ hx

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.exists_max_valuation_image {R T : Type u} [CommRing R] [CommRing T] (ν : T → ℝ)
    (hadd : ∀ a b, ν (a + b) ≤ max (ν a) (ν b)) (hmul : ∀ a b, ν (a * b) ≤ ν b)
    (f : R →+* T) (I : Ideal R) (hI : I.FG) :
    ∃ g ∈ I, ∀ y ∈ I.map f, ν y ≤ ν (f g) := by
  classical
  obtain ⟨s, rfl⟩ := hI
  obtain ⟨g, hg, hmax⟩ :=
    Finset.exists_max_image (insert 0 s) (fun x => ν (f x)) ⟨0, Finset.mem_insert_self _ _⟩
  refine ⟨g, ?_, ?_⟩
  · rcases Finset.mem_insert.1 hg with h | h
    · rw [h]
      exact zero_mem _
    · exact Ideal.subset_span h
  · intro y hy
    rw [Ideal.map_span] at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨x, hx, rfl⟩ := hx
      exact hmax x (Finset.mem_insert_of_mem hx)
    | zero =>
      have h0 := hmax 0 (Finset.mem_insert_self _ _)
      rwa [map_zero] at h0
    | add a b _ _ ha hb => exact (hadd a b).trans (max_le ha hb)
    | smul a x _ hx => exact (hmul a x).trans hx

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WittVectorPointMoving.MaximalValuationImage
