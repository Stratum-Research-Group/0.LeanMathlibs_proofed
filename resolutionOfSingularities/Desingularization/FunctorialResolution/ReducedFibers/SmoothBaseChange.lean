import Desingularization.FunctorialResolution.Ingredients.ReducedFiberOverLocalScheme
import Desingularization.FunctorialResolution.RegularityAlongSmooth.StalksAndLocalizations
import Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.ReducednessOfSmoothAlgebras
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace Desingularization.FunctorialResolution.ReducedFibers

theorem isReduced_of_isIso_stalkMap {X Z : Scheme.{u}} (g : X ⟶ Z) [IsReduced Z]
    (h : ∀ z : X, IsIso (g.stalkMap z)) : IsReduced X := by
  have : ∀ x : X, _root_.IsReduced (X.presheaf.stalk x) := fun x => by
    have := h x
    have := isReduced_stalk_of_isReduced Z (g x)
    let e := (asIso (g.stalkMap x)).commRingCatIsoToRingEquiv
    exact isReduced_of_injective e.symm.toRingHom e.symm.injective
  exact isReduced_of_isReduced_stalk X

theorem fiber_isReduced_of_smooth_baseChange : Desingularization.FunctorialResolution.Ingredients.ReducedFiberOfSmoothOverLocalScheme.{u} := by
  intro W Y Y' c _ e x y
  have := Desingularization.FunctorialResolution.RegularityAlongSmooth.flat_fromSpecStalk Y' x
  let p := pullback.fst e (Y'.fromSpecStalk x)
  let ι := Y.fromSpecResidueField y
  have : Flat p := inferInstanceAs (Flat (pullback.fst e (Y'.fromSpecStalk x)))
  have : IsPreimmersion p := inferInstanceAs (IsPreimmersion (pullback.fst e (Y'.fromSpecStalk x)))
  have : Smooth (c.fiberToSpecResidueField y) := by
    change Smooth (pullback.snd c ι); infer_instance
  have : IsReduced (c.fiber y) :=
    Desingularization.FunctorialResolution.ReducednessUnderSmoothMaps.reduced_of_smooth_over_reduced
      (c.fiber y) (Spec (Y.residueField y)) (c.fiberToSpecResidueField y)
  let g : (p ≫ c).fiber y ⟶ c.fiber y :=
    (pullbackRightPullbackFstIso c ι p).inv ≫ pullback.snd p (pullback.fst c ι)
  have : Flat (pullback.snd p (pullback.fst c ι)) := inferInstance
  have : IsPreimmersion (pullback.snd p (pullback.fst c ι)) := inferInstance
  have : Flat g := inferInstanceAs (Flat ((pullbackRightPullbackFstIso c ι p).inv ≫ pullback.snd p (pullback.fst c ι)))
  have : IsPreimmersion g := inferInstanceAs (IsPreimmersion ((pullbackRightPullbackFstIso c ι p).inv ≫ pullback.snd p (pullback.fst c ι)))
  exact isReduced_of_isIso_stalkMap g fun z =>
    Desingularization.FunctorialResolution.RegularityAlongSmooth.isIso_stalkMap_of_flat_preimmersion g z

end Desingularization.FunctorialResolution.ReducedFibers
