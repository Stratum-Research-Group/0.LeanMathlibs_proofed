import Desingularization.FunctorialResolution.BlowupTowerSchemes.ChartEmbedding
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplementExtra
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes

variable {A : Type u} [CommRing A]

noncomputable abbrev specFractionRingToSpec (A : Type u) [CommRing A] : Spec (CommRingCat.of (FractionRing A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))

theorem preimage_top_specFractionRingToSpec : specFractionRingToSpec A ⁻¹ᵁ (⊤ : (Spec (CommRingCat.of A)).Opens) = ⊤ := by
  exact Scheme.Hom.preimage_top _

theorem generic_section_top_eq_algebraMap (y : Γ(Spec (CommRingCat.of A), ⊤)) :
    genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec y = algebraMap A (FractionRing A) ((Scheme.ΓSpecIso (CommRingCat.of A)).hom y) := by
  have hnat := congrArg (fun φ => φ.hom y)
    (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom (algebraMap A (FractionRing A))))
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at hnat
  rw [← hnat]
  rfl

noncomputable def chartsOfSpec (A : Type u) [CommRing A] : FractionFieldAffineCover A (Spec (CommRingCat.of A)) PUnit.{u+1} where
  genericPoint := specFractionRingToSpec A
  chartOpen := fun _ => ⟨⊤, isAffineOpen_top _⟩
  ring := fun _ => ⊥
  iSup_chartOpen := by simp
  preimage_chartOpen := fun _ => preimage_top_specFractionRingToSpec
  inj := fun _ => by
    intro y₁ y₂ h
    have h' : genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec y₁ = genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec y₂ := h
    rw [generic_section_top_eq_algebraMap, generic_section_top_eq_algebraMap] at h'
    have := IsFractionRing.injective A (FractionRing A) h'
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).hom).1 this
  mem_ring_iff := fun _ x => by
    show x ∈ (⊥ : Subalgebra A (FractionRing A)) ↔ ∃ y, genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec y = x
    rw [Algebra.mem_bot]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(Scheme.ΓSpecIso (CommRingCat.of A)).inv a, ?_⟩
      rw [generic_section_top_eq_algebraMap]
      congr 1
      exact congrArg (fun φ => φ.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
    · rintro ⟨y, rfl⟩
      exact ⟨_, (generic_section_top_eq_algebraMap y).symm⟩
  ring_fg := fun _ => Subalgebra.fg_bot

theorem chartEmbedding_chartsOfSpec :
    chartEmbedding (specFractionRingToSpec A) ⟨⊤, isAffineOpen_top _⟩ preimage_top_specFractionRingToSpec ⊥ ((chartsOfSpec A).inj PUnit.unit) ((chartsOfSpec A).mem_ring_iff PUnit.unit) =
      Spec.map (CommRingCat.ofHom (algebraMap A (⊥ : Subalgebra A (FractionRing A)))) := by
  have htop : (isAffineOpen_coe (⟨⊤, isAffineOpen_top _⟩ : (Spec (CommRingCat.of A)).affineOpens)).fromSpec =
      (Spec (CommRingCat.of A)).isoSpec.inv := IsAffineOpen.fromSpec_top
  unfold chartEmbedding
  rw [htop, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  congr 1
  ext a
  show genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec
      ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a) = algebraMap A (FractionRing A) a
  rw [generic_section_top_eq_algebraMap, Iso.inv_hom_id_apply]

theorem chartEmbedding_comp_eq_specMap {S : Scheme.{u}} (π : S ⟶ Spec (CommRingCat.of A)) (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S)
    (hη : η ≫ π = specFractionRingToSpec A) (U : S.affineOpens) (hpre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (R : Subalgebra A (FractionRing A))
    (hinj : Function.Injective (genericSection η U hpre)) (hrange : ∀ x, x ∈ R ↔ ∃ y, genericSection η U hpre y = x) :
    chartEmbedding η U hpre R hinj hrange ≫ π = Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (chartEmbedding η U hpre R hinj hrange ≫ π)
  rw [← hφ]
  congr 1
  have h1 := spec_map_comp_chartEmbedding η U hpre R hinj hrange
  have h2 : Spec.map (CommRingCat.ofHom R.val.toRingHom) ≫ Spec.map φ =
      Spec.map (CommRingCat.ofHom R.val.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap A R)) := by
    rw [hφ, ← Category.assoc, h1, hη, specFractionRingToSpec, ← Spec.map_comp]
    congr 1
  rw [← Spec.map_comp, ← Spec.map_comp] at h2
  have h3 := Spec.map_injective h2
  ext a
  exact congrArg (fun g => g.hom a) h3

theorem map_chartRingEquiv_span_preimage {S : Scheme.{u}} (η : Spec (CommRingCat.of (FractionRing A)) ⟶ S) (U : S.affineOpens)
    (hpre : η ⁻¹ᵁ (U : S.Opens) = ⊤) (R : Subalgebra A (FractionRing A))
    (hinj : Function.Injective (genericSection η U hpre)) (hrange : ∀ x, x ∈ R ↔ ∃ y, genericSection η U hpre y = x)
    (G : Set (FractionRing A)) :
    (Ideal.span (genericSection η U hpre ⁻¹' G)).map (chartSectionsEquiv η U hpre R hinj hrange).toRingHom =
      Ideal.span (((↑) : R → FractionRing A) ⁻¹' G) := by
  rw [Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    obtain ⟨y, rfl⟩ := (chartSectionsEquiv η U hpre R hinj hrange).surjective x
    exact ⟨y, by simpa using hx, rfl⟩

theorem eq_specIdealSheaf_span {ι : Type*} (c : ι → A) (I : (Spec (CommRingCat.of A)).IdealSheafData)
    (hI : I.ideal ⟨⊤, isAffineOpen_top _⟩ =
      Ideal.span (genericSection (specFractionRingToSpec A) ⊤ preimage_top_specFractionRingToSpec ⁻¹' Set.range (fun l => algebraMap A (FractionRing A) (c l)))) :
    I = Desingularization.FunctorialResolution.Ingredients.specIdealSheafOfIdeal (Ideal.span (Set.range c)) := by
  apply Scheme.IdealSheafData.ext_of_isAffine
  rw [hI]
  show _ = (Desingularization.Blowup.specIdealSheaf (Ideal.span (Set.range c))).ideal ⟨⊤, isAffineOpen_top _⟩
  rw [Desingularization.Blowup.specIdealSheaf_ideal_top, Ideal.map_span]
  congr 1
  ext y
  simp only [Set.mem_preimage, Set.mem_range, Set.mem_image, generic_section_top_eq_algebraMap]
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨c l, ⟨l, rfl⟩, ?_⟩
    have hc := IsFractionRing.injective A (FractionRing A) hl
    rw [hc, Iso.hom_inv_id_apply]
  · rintro ⟨a, ⟨l, rfl⟩, rfl⟩
    exact ⟨l, by rw [Iso.inv_hom_id_apply]⟩

end Desingularization.FunctorialResolution.BlowupTowerSchemes
