import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.FractionSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.SectionsImage
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {X : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} [IsDomain (WittVector p O ⧸ Ideal.span {ξ})]
  (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X)

noncomputable abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) := genericPoint _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) : g.base (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec (ξ := ξ)) ∈ U :=
  show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec ∈ g ⁻¹ᵁ U by rw [hU]; trivial

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.presheaf_map_top_injective (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) :
    Function.Injective ((Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ}))).presheaf.map
      (homOfLE hU.ge).op).hom := by
  have hiso : IsIso (homOfLE hU.ge).op := ⟨⟨(homOfLE hU.le).op, rfl, rfl⟩⟩
  exact (ConcreteCategory.bijective_of_isIso _).1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) (b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0 ↔ IsUnit ((X.presheaf.germ U _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g U hU)).hom b) := by
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0 ↔ (g.app U).hom b ≠ 0 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
    rw [Ne, Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _),
      map_eq_zero_iff _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1,
      map_eq_zero_iff _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.presheaf_map_top_injective g U hU)]
  rw [h1, ← isUnit_map_iff (g.stalkMap _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec).hom, Scheme.Hom.germ_stalkMap_apply, isUnit_iff_ne_zero, Ne, Ne]
  exact not_congr (map_eq_zero_iff _ (germ_injective_of_isIntegral (X := Spec _) (U := g ⁻¹ᵁ U) _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g U hU))).symm

variable {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
  [FaithfulSMul (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.ι_app_bijective_of_le (U : X.Opens) (hUc : U ≤ Uc) : Function.Bijective (Uc.ι.app U).hom := by
  have hle : Uc.ι ''ᵁ Uc.ι ⁻¹ᵁ U = U := by
    ext x; simp only [Scheme.Hom.coe_image, Scheme.Hom.coe_preimage, Set.image_preimage_eq_inter_range,
      Scheme.Opens.range_ι]
    exact ⟨fun h => h.1, fun h => ⟨h, hUc h⟩⟩
  rw [Scheme.Opens.ι_app]
  have hiso : IsIso (homOfLE (x := Uc.ι ''ᵁ Uc.ι ⁻¹ᵁ U) (Set.image_preimage_subset _ _)).op :=
    ⟨⟨(homOfLE hle.ge).op, rfl, rfl⟩⟩
  exact ConcreteCategory.bijective_of_isIso (X.presheaf.map (homOfLE _).op)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint (hg : g ⁻¹ᵁ Uc = ⊤) : (Uc : Scheme.{u}) := ⟨g.base _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g Uc hg⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ_imageOfGenericPoint (hg : g ⁻¹ᵁ Uc = ⊤) (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤) (b : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU b ≠ 0 ↔
      IsUnit (((Uc : Scheme.{u}).presheaf.germ (Uc.ι ⁻¹ᵁ U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.genericPointOfSpec_map_mem g U hU)).hom
        ((Uc.ι.app U).hom b)) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.sectionValue_ne_zero_iff_isUnit_germ]
  refine (isUnit_map_iff (Uc.ι.stalkMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.imageOfGenericPoint g hg)).hom _).symm.trans ?_
  erw [Scheme.Hom.germ_stalkMap_apply]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.isUnit_germ_of_eq {U : (Uc : Scheme.{u}).Opens} {b : Γ((Uc : Scheme.{u}), U)} (x y : (Uc : Scheme.{u})) (hx : x ∈ U)
    (hy : y ∈ U) (e : x = y) (h : IsUnit (((Uc : Scheme.{u}).presheaf.germ U x hx).hom b)) :
    IsUnit (((Uc : Scheme.{u}).presheaf.germ U y hy).hom b) := by
  subst e; exact h

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltPointRealization.GenericPointOfSpec
