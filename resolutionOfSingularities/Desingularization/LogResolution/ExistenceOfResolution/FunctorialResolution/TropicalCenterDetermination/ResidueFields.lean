import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.TropicalValues
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueFields
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueFieldMap_bijective_of_mono {X Y : Scheme.{u}} (g : X ⟶ Y) [LocallyOfFiniteType g] [Mono g] (x : X) :
    Function.Bijective (g.residueFieldMap x).hom := by
  let _ := (g.residueFieldMap x).hom.toAlgebra
  have hui : UniversallyInjective g := inferInstance
  have hpi := ((tfae_universallyInjective g).out 1 3).mp hui
  have : IsPurelyInseparable (Y.residueField (g x)) (X.residueField x) := hpi.2 x
  exact IsPurelyInseparable.bijective_algebraMap_of_isSeparable _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueFieldMap_bijective_of_mono_restrict {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f] (O : Y.Opens) [Mono (f ∣_ O)]
    (x : X) (hx : f x ∈ O) : Function.Bijective (f.residueFieldMap x).hom := by
  let x' : (f ⁻¹ᵁ O).toScheme := ⟨x, hx⟩
  have hg := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueFieldMap_bijective_of_mono (f ∣_ O) x'
  have e1 := Scheme.residueFieldMap_comp (f ∣_ O) O.ι x'
  have e2 := Scheme.residueFieldMap_comp (f ⁻¹ᵁ O).ι f x'
  have e3 := Scheme.Hom.residueFieldMap_congr (morphismRestrict_ι f O) x'
  rw [e1, e2] at e3
  have hgi : IsIso ((f ∣_ O).residueFieldMap x') :=
    (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).mpr hg
  have h0 : IsIso (O.ι.residueFieldMap ((f ∣_ O) x') ≫ (f ∣_ O).residueFieldMap x') := inferInstance
  rw [e3] at h0
  have h2 : IsIso (f.residueFieldMap ((f ⁻¹ᵁ O).ι x') ≫ (f ⁻¹ᵁ O).ι.residueFieldMap x') :=
    @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ (Iso.isIso_hom _) h0
  have h3 : IsIso (f.residueFieldMap ((f ⁻¹ᵁ O).ι x')) :=
    IsIso.of_isIso_comp_right _ ((f ⁻¹ᵁ O).ι.residueFieldMap x')
  exact ConcreteCategory.bijective_of_isIso (f.residueFieldMap ((f ⁻¹ᵁ O).ι x'))

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_appLE {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (V : Y.Opens) (hxV : f x ∈ V) (U : X.Opens)
    (hUV : U ≤ f ⁻¹ᵁ V) (hxU : x ∈ U) (a : Γ(Y, V)) :
    X.evaluation U x hxU (f.appLE V U hUV a) = f.residueFieldMap x (Y.evaluation V (f x) hxV a) := by
  rw [Scheme.evaluation_naturality_apply, Scheme.Hom.appLE, CommRingCat.comp_apply]
  simp only [← Scheme.germ_residue, CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_residueField {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (hsurj : Function.Surjective (f.residueFieldMap x).hom)
    (V : Y.affineOpens) (hxV : f x ∈ V.1) (z : X.residueField x) :
    ∃ a b : Γ(Y, V.1), f x ∈ Y.basicOpen b ∧
      z * f.residueFieldMap x (Y.evaluation V.1 (f x) hxV b) = f.residueFieldMap x (Y.evaluation V.1 (f x) hxV a) := by
  obtain ⟨z0, hz0⟩ := hsurj z
  obtain ⟨g, rfl⟩ := Y.residue_surjective (f x) z0
  let _ := Y.presheaf.algebra_section_stalk ⟨f x, hxV⟩
  have hloc := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen V).isLocalization_stalk ⟨f x, hxV⟩
  obtain ⟨⟨a, ⟨b, hb⟩⟩, rfl⟩ :=
    IsLocalization.mk'_surjective ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isAffineOpen_affineOpen V).primeIdealOf ⟨f x, hxV⟩).asIdeal.primeCompl g
  refine ⟨a, b, ?_, ?_⟩
  · have hu : IsUnit (algebraMap Γ(Y, V.1) (Y.presheaf.stalk (f x)) b) := IsLocalization.map_units _ ⟨b, hb⟩
    exact (Y.mem_basicOpen b (f x) hxV).mpr hu
  · rw [← hz0, ← map_mul]
    congr 1
    have hspec := IsLocalization.mk'_spec (Y.presheaf.stalk (f x)) a ⟨b, hb⟩
    rw [← Scheme.germ_residue, CommRingCat.comp_apply, CommRingCat.comp_apply, ← map_mul]
    exact congrArg (Y.residue (f x)) hspec

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_evaluation {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (hsurj : Function.Surjective (f.residueFieldMap x).hom)
    (V : Y.affineOpens) (hxV : f x ∈ V.1) (U : X.Opens) (hUV : U ≤ f ⁻¹ᵁ V.1) (hxU : x ∈ U) (s : Γ(X, U)) :
    ∃ a b : Γ(Y, V.1), f x ∈ Y.basicOpen b ∧
      X.evaluation U x hxU s * X.evaluation U x hxU (f.appLE V.1 U hUV b) =
        X.evaluation U x hxU (f.appLE V.1 U hUV a) := by
  obtain ⟨a, b, hb, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_residueField f x hsurj V hxV (X.evaluation U x hxU s)
  refine ⟨a, b, hb, ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_appLE f x V.1 hxV U hUV hxU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_appLE f x V.1 hxV U hUV hxU]
  exact h

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueFields
