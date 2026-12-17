import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.PowerSeriesLiftData.PowerSeriesLiftData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormModel.OffLocus
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.SpecSeparation
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.ringHom_eq_of_spec_comp_eq {V B : Scheme.{u}} (ρ : V ⟶ B) (U : B.Opens) [IsIso (ρ ∣_ U)] {A R : Type u} [CommRing A]
    [CommRing R] [IsDomain R] (c : Spec (CommRingCat.of A) ⟶ V) [IsOpenImmersion c] (q₁ q₂ : A →+* R)
    (hρ : Spec.map (CommRingCat.ofHom q₁) ≫ c ≫ ρ = Spec.map (CommRingCat.ofHom q₂) ≫ c ≫ ρ)
    (hgen : ∀ x : Spec (CommRingCat.of (FractionRing R)),
      (Spec.map (CommRingCat.ofHom q₁) ≫ c ≫ ρ) (Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) x) ∈ U) :
    q₁ = q₂ := by
  set e := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))) with he
  set g₁ := e ≫ Spec.map (CommRingCat.ofHom q₁) ≫ c with hg₁
  set g₂ := e ≫ Spec.map (CommRingCat.ofHom q₂) ≫ c with hg₂
  have hg : g₁ ≫ ρ = g₂ ≫ ρ := by
    simp only [hg₁, hg₂, Category.assoc]; rw [hρ]
  have hr₁ : Set.range g₁ ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show ρ (g₁ x) ∈ U
    have := hgen x
    simpa [hg₁, Scheme.Hom.comp_apply] using this
  have hr₂ : Set.range g₂ ⊆ Set.range (ρ ⁻¹ᵁ U).ι := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    show ρ (g₂ x) ∈ U
    have h1 : ρ (g₂ x) = ρ (g₁ x) := by
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hg]
    rw [h1]
    have := hgen x
    simpa [hg₁, Scheme.Hom.comp_apply] using this
  set l₁ := IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι g₁ hr₁
  set l₂ := IsOpenImmersion.lift (ρ ⁻¹ᵁ U).ι g₂ hr₂
  have hl : l₁ ≫ (ρ ∣_ U) = l₂ ≫ (ρ ∣_ U) := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, morphismRestrict_ι,
      IsOpenImmersion.lift_fac_assoc, IsOpenImmersion.lift_fac_assoc, hg]
  have hl' : l₁ = l₂ := by rwa [cancel_mono] at hl
  have hgg : g₁ = g₂ := by
    rw [← IsOpenImmersion.lift_fac (ρ ⁻¹ᵁ U).ι g₁ hr₁, ← IsOpenImmersion.lift_fac (ρ ⁻¹ᵁ U).ι g₂ hr₂]
    exact congrArg (· ≫ (ρ ⁻¹ᵁ U).ι) hl'
  have h2 : e ≫ Spec.map (CommRingCat.ofHom q₁) = e ≫ Spec.map (CommRingCat.ofHom q₂) := by
    rw [← cancel_mono c]; simpa [hg₁, hg₂, Category.assoc] using hgg
  rw [he, ← Spec.map_comp, ← Spec.map_comp, Spec.map_inj, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp] at h2
  have h3 := congrArg CommRingCat.Hom.hom h2
  simp only [CommRingCat.hom_ofHom] at h3
  ext a
  exact IsFractionRing.injective R (FractionRing R) (RingHom.congr_fun h3 a)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartLiftsToPowerSeries.SpecSeparation
