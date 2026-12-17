import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionTensorIdealMap
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem ideal_map_eq_comap {X Y : Scheme.{u}} (g : X ⟶ Y) [IsAffineHom g] (J : X.IdealSheafData)
    (U : Y.affineOpens) :
    (J.map g).ideal U = (J.ideal ⟨g ⁻¹ᵁ U, U.2.preimage g⟩).comap (g.app U).hom := by
  rw [Scheme.IdealSheafData.map, Scheme.Hom.ker_apply]
  ext x
  rw [Ideal.mem_comap, ← Scheme.IdealSheafData.ker_subschemeι_app J ⟨g ⁻¹ᵁ U, U.2.preimage g⟩,
    RingHom.mem_ker, RingHom.mem_ker]
  simp only [Scheme.Hom.comp_app]
  rfl

theorem comap_map_eq_of_isAffineHom {X Y : Scheme.{u}} (g : X ⟶ Y) [IsAffineHom g] (J : X.IdealSheafData)
    (h : ∀ U : Y.affineOpens,
      ((J.ideal ⟨g ⁻¹ᵁ U, U.2.preimage g⟩).comap (g.app U).hom).map (g.app U).hom =
        J.ideal ⟨g ⁻¹ᵁ U, U.2.preimage g⟩) :
    (J.map g).comap g = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (fun U : Y.affineOpens => (⟨g ⁻¹ᵁ U, U.2.preimage g⟩ : X.affineOpens)) ?_ ?_
  · rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top]
  · intro U
    rw [Scheme.IdealSheafData.comap_ideal_eq_map_appLE (J.map g) g U ⟨g ⁻¹ᵁ U, U.2.preimage g⟩ le_rfl,
      ideal_map_eq_comap, ← Scheme.Hom.app_eq_appLE]
    exact h U

theorem dense_of_isPushout {A₀ R C T : CommRingCat.{u}} {α : A₀ ⟶ R} {ι : A₀ ⟶ C} {f : R ⟶ T}
    {β : C ⟶ T} (H : IsPushout α ι f β) (K : Ideal A₀)
    (hC : ∀ x : C, ∃ a : A₀, x - ι a ∈ K.map ι.hom) :
    ∀ t : T, ∃ r : R, t - f r ∈ (K.map α.hom).map f.hom := by
  set L := (K.map α.hom).map f.hom with hL
  have hLβ : (K.map ι.hom).map β.hom = L := by
    rw [hL, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, H.w]
  let S : Subring T :=
    { carrier := {t | ∃ r : R, t - f r ∈ L}
      mul_mem' := by
        rintro t₁ t₂ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
        refine ⟨r₁ * r₂, ?_⟩
        have : t₁ * t₂ - f (r₁ * r₂) =
            f r₁ * (t₂ - f r₂) + (t₁ - f r₁) * f r₂ + (t₁ - f r₁) * (t₂ - f r₂) := by
          rw [map_mul]; ring
        rw [this]
        exact L.add_mem (L.add_mem (L.mul_mem_left _ h₂) (L.mul_mem_right _ h₁))
          (L.mul_mem_left _ h₂)
      one_mem' := ⟨1, by simp⟩
      add_mem' := by
        rintro t₁ t₂ ⟨r₁, h₁⟩ ⟨r₂, h₂⟩
        refine ⟨r₁ + r₂, ?_⟩
        have : t₁ + t₂ - f (r₁ + r₂) = (t₁ - f r₁) + (t₂ - f r₂) := by rw [map_add]; abel
        rw [this]; exact L.add_mem h₁ h₂
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := by
        rintro t ⟨r, h⟩
        refine ⟨-r, ?_⟩
        have : -t - f (-r) = -(t - f r) := by rw [map_neg]; abel
        rw [this]; exact L.neg_mem h }
  have hle : Subring.closure (Set.range f ∪ Set.range β) ≤ S := by
    rw [Subring.closure_le]
    rintro t (⟨r, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨r, by simp⟩
    · obtain ⟨a, ha⟩ := hC x
      refine ⟨α a, ?_⟩
      have h1 : f (α a) = β (ι a) := by
        rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, H.w]
      rw [h1, ← map_sub, ← hLβ]
      exact Ideal.mem_map_of_mem _ ha
  intro t
  have : t ∈ S := hle (by rw [CommRingCat.closure_range_union_range_eq_top_of_isPushout H]; trivial)
  exact this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion
