import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.StalkIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.StalkLifts
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.exists_stalk_lift {X : Scheme.{u}} (W : X.affineOpens) {x : X} (hx : x ∈ W.1) {R : Type u} [CommRing R]
    (η : Γ(X, W.1) →+* R) (hη : ∀ a, IsUnit (X.presheaf.germ W.1 x hx a) → IsUnit (η a)) :
    ∃ φ : X.presheaf.stalk x →+* R, (∀ a, φ (X.presheaf.germ W.1 x hx a) = η a) ∧
      ∀ z, ∃ a s, IsUnit (X.presheaf.germ W.1 x hx s) ∧
        z * X.presheaf.germ W.1 x hx s = X.presheaf.germ W.1 x hx a := by
  let _ := TopCat.Presheaf.algebra_section_stalk X.presheaf (⟨x, hx⟩ : W.1)
  have hl : IsLocalization.AtPrime (X.presheaf.stalk x) (W.2.primeIdealOf ⟨x, hx⟩).asIdeal :=
    W.2.isLocalization_stalk ⟨x, hx⟩
  have hu : ∀ y : (W.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl, IsUnit (η y) :=
    fun y => hη y ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.isUnit_germ_iff_not_mem_primeIdealOf hx y).2 y.2)
  refine ⟨IsLocalization.lift hu, fun a => IsLocalization.lift_eq hu a, fun z => ?_⟩
  obtain ⟨⟨a, s⟩, hz⟩ := IsLocalization.surj (W.2.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl z
  exact ⟨a, s, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealValuationMaximalIdeal.isUnit_germ_iff_not_mem_primeIdealOf hx s).2 s.2, hz⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SquareZeroPointMaps.StalkLifts
