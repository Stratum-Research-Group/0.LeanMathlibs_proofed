import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.Generizations
open AlgebraicGeometry CategoryTheory IsLocalRing

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.exists_generization_of_prime {X : Scheme.{u}} (x : X) (P : Ideal (X.presheaf.stalk x)) [hP : P.IsPrime] :
    ∃ (x' : X) (h : x' ⤳ x), ∀ a : X.presheaf.stalk x,
      IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∉ P := by
  let p : Spec (X.presheaf.stalk x) := (⟨P, hP⟩ : PrimeSpectrum (X.presheaf.stalk x))
  have hx' : (X.fromSpecStalk x) p ⤳ x := by
    have hmem : (X.fromSpecStalk x) p ∈ Set.range (X.fromSpecStalk x) := ⟨p, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hmem
    exact hmem
  refine ⟨_, hx', fun a => ?_⟩
  let _ : Algebra (X.presheaf.stalk x) ((Spec (X.presheaf.stalk x)).presheaf.stalk p) :=
    StructureSheaf.stalkAlgebra _ p
  have hl : IsLocalization.AtPrime ((Spec (X.presheaf.stalk x)).presheaf.stalk p) P :=
    StructureSheaf.IsLocalization.to_stalk _ p
  have key : ((X.fromSpecStalk x).stalkMap p).hom (X.presheaf.stalkSpecializes hx' a) =
      algebraMap (X.presheaf.stalk x) _ a := by
    obtain ⟨U, hxU, s, rfl⟩ := X.presheaf.exists_germ_eq a
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply, Scheme.Hom.germ_stalkMap_apply,
      Scheme.fromSpecStalk_app hxU]
    simp only [CommRingCat.comp_apply]
    exact (TopCat.Presheaf.germ_res_apply _ _ _ _ _).trans rfl
  have hloc : IsLocalHom ((X.fromSpecStalk x).stalkMap p).hom := (X.fromSpecStalk x).prop p
  rw [← isUnit_map_iff ((X.fromSpecStalk x).stalkMap p).hom, key]
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ P a

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GoodnessOnClosedSubschemes.Generizations
