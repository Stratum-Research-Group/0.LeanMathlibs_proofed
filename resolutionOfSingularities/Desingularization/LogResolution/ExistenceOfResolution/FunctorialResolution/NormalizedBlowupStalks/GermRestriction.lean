import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.Restriction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.GermRestriction
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

section

set_option backward.isDefEq.respectTransparency false in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.germ_restrict_stalkMap {S W : Scheme.{u}} (π : W ⟶ S) (U : S.Opens) (x : W) (hx : x ∈ π ⁻¹ᵁ U) :
    U.topIso.inv ≫ U.toScheme.presheaf.germ ⊤ ((π ∣_ U) (⟨x, hx⟩ : (π ⁻¹ᵁ U).toScheme)) trivial ≫
      (π ∣_ U).stalkMap (⟨x, hx⟩ : (π ⁻¹ᵁ U).toScheme) ≫
      ((π ⁻¹ᵁ U).stalkIso (⟨x, hx⟩ : (π ⁻¹ᵁ U).toScheme)).hom = π.app U ≫ W.presheaf.germ (π ⁻¹ᵁ U) x hx := by
  rw [Scheme.Hom.germ_stalkMap_assoc, Scheme.Opens.germ_stalkIso_hom]
  rw [morphismRestrict_app]
  simp only [Scheme.Opens.topIso_inv, Category.assoc, TopCat.Presheaf.germ_res]
  rw [← Category.assoc, Scheme.Hom.naturality, Category.assoc, TopCat.Presheaf.germ_res]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.appLE_opens_ι_eq {S : Scheme.{u}} (U : S.Opens) (e : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) :
    U.ι.appLE U ⊤ e = U.topIso.inv := by
  rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupStalks.GermRestriction
