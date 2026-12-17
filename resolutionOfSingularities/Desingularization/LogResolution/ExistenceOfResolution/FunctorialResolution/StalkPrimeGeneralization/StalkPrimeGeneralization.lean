import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.StalkLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkPrimeGeneralization.StalkPrimeGeneralization
open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkPrimeGeneralization.exists_specializes_of_isPrime_stalk {X : Scheme.{u}} (z : X) (P : Ideal (X.presheaf.stalk z)) (hP : P.IsPrime) :
    ∃ (x' : X) (h : x' ⤳ z), ∀ a, ¬ IsUnit (X.presheaf.stalkSpecializes h a) ↔ a ∈ P := by
  let R := X.presheaf.stalk z
  let q : Spec R := (⟨P, hP⟩ : PrimeSpectrum R)
  let f := X.fromSpecStalk z
  have hr : f q ∈ Set.range f := ⟨q, rfl⟩
  rw [Scheme.range_fromSpecStalk] at hr
  have h : f q ⤳ z := hr
  refine ⟨f q, h, fun a => ?_⟩
  have key : f.stalkMap q (X.presheaf.stalkSpecializes h a) =
      (Spec R).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso R).inv a) := by
    obtain ⟨U, hzU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    have hxU : f q ∈ U := h.mem_open U.2 hzU
    rw [TopCat.Presheaf.germ_stalkSpecializes_apply,
      Scheme.Hom.germ_stalkMap_apply f U q hxU s,
      Scheme.fromSpecStalk_app (X := X) (x := z) hzU]
    simp only [CommRingCat.comp_apply]
    exact TopCat.Presheaf.germ_res_apply _ _ _ _ _
  have hu : IsUnit ((Spec R).presheaf.germ ⊤ q trivial ((Scheme.ΓSpecIso R).inv a)) ↔ a ∉ P :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isUnit_germ_globalSection_iff (A := R) (⟨P, hP⟩ : PrimeSpectrum R) a
  rw [← isUnit_map_iff (f.stalkMap q).hom, key, hu, not_not]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StalkPrimeGeneralization.StalkPrimeGeneralization
