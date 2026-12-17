import Desingularization.FunctorialResolution.BlowupTowerSchemes.IntegralClosureFiniteness
import Desingularization.FunctorialResolution.NormalizedTower.NormalizedBlowupCriteria
import Desingularization.FunctorialResolution.AffineCharts.NormalizationOverCharts
import Desingularization.FunctorialResolution.AffineCharts.FractionRingToBlowup
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory

universe u

namespace Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts

variable {A : Type u} [CommRing A]

noncomputable def fractionFieldSectionsEquiv (W : (Spec (CommRingCat.of (FractionRing A))).Opens) (h : W = ⊤) :
    Γ(Spec (CommRingCat.of (FractionRing A)), W) ≃+* FractionRing A :=
  ((Spec (CommRingCat.of (FractionRing A))).presheaf.mapIso (eqToIso h.symm).op ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (FractionRing A))).commRingCatIsoToRingEquiv

theorem genericSection_eq {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (x : Γ(B, V)) : genericSection f V h x = fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (f.app V x) := by
  have e : (homOfLE h.ge).op = (eqToHom h.symm).op := Subsingleton.elim _ _
  simp only [genericSection, fractionFieldSectionsEquiv, RingHom.comp_apply, Scheme.Hom.appLE, e]
  rfl

noncomputable def sectionsEquiv {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection f V h))
    (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) : Γ(B, V) ≃+* T :=
  RingEquiv.ofBijective ((genericSection f V h).codRestrict T.toSubring fun y => (hrange _).mpr ⟨y, rfl⟩)
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), fun x => by
      obtain ⟨y, hy⟩ := (hrange x).mp x.2
      exact ⟨y, Subtype.ext hy⟩⟩

@[simp] theorem sectionsEquiv_apply {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection f V h))
    (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) (y : Γ(B, V)) :
    (sectionsEquiv f V h T hinj hrange y : FractionRing A) = genericSection f V h y := rfl

theorem isIntegral_iff {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (V : B.Opens)
    (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A)) (hinj : Function.Injective (genericSection f V h))
    (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x) (y : Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ V)) :
    letI := (f.app V).hom.toAlgebra
    IsIntegral Γ(B, V) y ↔ IsIntegral T (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h y) := by
  let _ := (f.app V).hom.toAlgebra
  constructor
  · intro hy
    refine IsIntegral.map_of_comp_eq (sectionsEquiv f V h T hinj hrange).toRingHom (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).toRingHom ?_ hy
    ext x
    show ((sectionsEquiv f V h T hinj hrange x : T) : FractionRing A) = fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (f.app V x)
    rw [sectionsEquiv_apply, genericSection_eq]
  · intro hy
    have := IsIntegral.map_of_comp_eq (sectionsEquiv f V h T hinj hrange).symm.toRingHom
      (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).symm.toRingHom ?_ hy
    · simpa only [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply] using this
    ext x
    show f.app V ((sectionsEquiv f V h T hinj hrange).symm x) = (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).symm (x : FractionRing A)
    apply (fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).injective
    rw [RingEquiv.apply_symm_apply, ← genericSection_eq, ← sectionsEquiv_apply f V h T hinj hrange, RingEquiv.apply_symm_apply]

theorem bijective_of_genericSection {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) (U : B.Opens)
    (h : f ⁻¹ᵁ U = ⊤) (hinj : Function.Injective (genericSection f U h))
    (hcl : ∀ x : FractionRing A, (genericSection f U h).IsIntegralElem x → ∃ z, genericSection f U h z = x) :
    letI := (f.app U).hom.toAlgebra
    Function.Bijective (algebraMap Γ(B, U) (integralClosure Γ(B, U) Γ(Spec (CommRingCat.of (FractionRing A)),
      f ⁻¹ᵁ U))) := by
  let _ := (f.app U).hom.toAlgebra
  have hk : ∀ z, fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h (f.app U z) = genericSection f U h z := fun z => (genericSection_eq f U h z).symm
  have hcomp : ((fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h : Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ U) →+* FractionRing A).comp
      (algebraMap Γ(B, U) Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ U))) = genericSection f U h :=
    RingHom.ext fun z => hk z
  constructor
  · intro a b hab
    apply hinj
    rw [← hk, ← hk]
    exact congrArg (fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h) (congrArg Subtype.val hab)
  · rintro ⟨y, hy⟩
    obtain ⟨p, hpm, hp⟩ := hy
    have hint : (genericSection f U h).IsIntegralElem (fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h y) := by
      refine ⟨p, hpm, ?_⟩
      have := congrArg (fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h : Γ(Spec (CommRingCat.of (FractionRing A)), f ⁻¹ᵁ U) →+*
        FractionRing A) hp
      rw [map_zero, Polynomial.hom_eval₂, hcomp] at this
      exact this
    obtain ⟨z, hz⟩ := hcl _ hint
    refine ⟨z, Subtype.ext ?_⟩
    apply (fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h).injective
    show fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h (f.app U z) = fractionFieldSectionsEquiv (f ⁻¹ᵁ U) h y
    rw [hk, hz]

theorem genericSection_normalization {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) [QuasiCompact f]
    [QuasiSeparated f] (V : B.Opens) (hV : IsAffineOpen V) (h : f ⁻¹ᵁ V = ⊤)
    (h' : f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) = ⊤) (y : Γ(f.normalization, f.fromNormalization ⁻¹ᵁ V)) :
    genericSection f.toNormalization _ h' y = fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h ((f.normalizationObjIso hV).hom y).1 := by
  let _ := (f.app V).hom.toAlgebra
  have e0 : f ⁻¹ᵁ V ≤ f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) := by
    simp [← Scheme.Hom.comp_preimage]
  have hv := congrArg (fun φ => φ.hom y) (f.normalizationObjIso_hom_val hV)
  simp only [CommRingCat.comp_apply] at hv
  have e1 : f.toNormalization.appLE _ ⊤ h'.ge = f.toNormalization.appLE _ (f ⁻¹ᵁ V) e0 ≫
      (Spec (CommRingCat.of (FractionRing A))).presheaf.map (eqToHom h.symm).op :=
    (Scheme.Hom.appLE_map _ _ _).symm
  simp only [genericSection, fractionFieldSectionsEquiv, RingHom.comp_apply, e1]
  rw [CommRingCat.hom_comp, RingHom.comp_apply, ← hv]
  rfl

theorem normalization_chart {B : Scheme.{u}} (f : Spec (CommRingCat.of (FractionRing A)) ⟶ B) [QuasiCompact f]
    [QuasiSeparated f] (V : B.Opens) (hV : IsAffineOpen V) (h : f ⁻¹ᵁ V = ⊤) (T : Subalgebra A (FractionRing A))
    (hinj : Function.Injective (genericSection f V h)) (hrange : ∀ x, x ∈ T ↔ ∃ y, genericSection f V h y = x)
    (h' : f.toNormalization ⁻¹ᵁ (f.fromNormalization ⁻¹ᵁ V) = ⊤) :
    Function.Injective (genericSection f.toNormalization _ h') ∧
      ∀ x, x ∈ (integralClosure T (FractionRing A)).restrictScalars A ↔ ∃ y, genericSection f.toNormalization _ h' y = x := by
  let _ := (f.app V).hom.toAlgebra
  let E := (f.normalizationObjIso hV).commRingCatIsoToRingEquiv
  have hk : ∀ y, genericSection f.toNormalization _ h' y = fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h (E y).1 := genericSection_normalization f V hV h h'
  refine ⟨fun a b hab => ?_, fun x => ?_⟩
  · rw [hk, hk] at hab
    exact E.injective (Subtype.ext ((fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).injective hab))
  · rw [Subalgebra.mem_restrictScalars, mem_integralClosure_iff]
    constructor
    · intro hx
      have hy : IsIntegral Γ(B, V) ((fractionFieldSectionsEquiv (f ⁻¹ᵁ V) h).symm x) := by
        rw [isIntegral_iff f V h T hinj hrange, RingEquiv.apply_symm_apply]; exact hx
      refine ⟨E.symm ⟨_, hy⟩, ?_⟩
      rw [hk, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    · rintro ⟨y, rfl⟩
      rw [hk, ← isIntegral_iff f V h T hinj hrange]
      exact (E y).2

end Desingularization.FunctorialResolution.BlowupTowerSchemes.NormalizationCharts
