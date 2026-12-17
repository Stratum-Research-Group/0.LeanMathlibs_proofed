import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.NormalizationUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.NormalizationUniqueness
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.eq_id_of_comp_eq_of_isIso_restrict_dense {X Y : Scheme.{u}} [IsReduced Y] (ν : Y ⟶ X) [IsSeparated ν] (V : X.Opens)
    (hd : Dense (ν ⁻¹ᵁ V : Set Y)) [IsIso (ν ∣_ V)] (a : Y ⟶ Y) (ha : a ≫ ν = ν) : a = 𝟙 Y := by
  have := AlgebraicGeometry.Opens.isDominant_ι hd
  refine ext_of_isDominant_of_isSeparated ν (by simp [ha]) (ν ⁻¹ᵁ V).ι ?_
  have H : Set.range ((ν ⁻¹ᵁ V).ι ≫ a).base ⊆ Set.range (ν ⁻¹ᵁ V).ι.base := by
    rintro _ ⟨s, rfl⟩
    rw [Scheme.Opens.range_ι]
    have e : ν (a ((ν ⁻¹ᵁ V).ι s)) = ν ((ν ⁻¹ᵁ V).ι s) := by
      rw [← Scheme.Hom.comp_apply, ha]
    show ν (((ν ⁻¹ᵁ V).ι ≫ a) s) ∈ V
    rw [Scheme.Hom.comp_apply, e]
    exact s.2
  set a' := IsOpenImmersion.lift (ν ⁻¹ᵁ V).ι ((ν ⁻¹ᵁ V).ι ≫ a) H
  have h1 : a' ≫ (ν ⁻¹ᵁ V).ι = (ν ⁻¹ᵁ V).ι ≫ a := IsOpenImmersion.lift_fac _ _ _
  have h2 : a' ≫ ν ∣_ V = ν ∣_ V := by
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, reassoc_of% h1, ha]
  have h3 : a' = 𝟙 _ := by rw [← cancel_mono (ν ∣_ V), h2, Category.id_comp]
  rw [← h1, h3, Category.id_comp, Category.comp_id]

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.NormalizationUniqueness.NormalizationUniqueness
