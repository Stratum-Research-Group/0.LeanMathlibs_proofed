import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.RegularLocalFibersOfSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.PushoutFiberRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.BlowupFlatBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.ResolutionByOneBlowup.ResolutionByOneBlowup
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

universe u

namespace Desingularization.LogResolution.SeparableExtensions.FlatRegularFibers

variable {A B : Type u} [CommRing A] [CommRing B] [IsNoetherianRing A] [IsNoetherianRing B] [Algebra A B]

theorem hasRegularLocalFibers_stalkMap_of_isPullback (hreg : IsRegularAlgebra A B) {Y Y₀ : Scheme.{u}} {g : Y ⟶ Y₀} {f : Y ⟶ Spec (CommRingCat.of B)}
    {f₀ : Y₀ ⟶ Spec (CommRingCat.of A)} [LocallyOfFiniteType f₀] (hP : IsPullback g f f₀ (specMap A B)) (y : Y) :
    HasRegularLocalFibers (g.stalkMap y).hom := by
  have h := hP.isoPullback_hom_fst
  generalize hP.isoPullback = e at h
  subst h
  have h1 : HasRegularLocalFibers ((pullback.fst f₀ (specMap A B)).stalkMap (e.hom y)).hom :=
    fun Q _ => stalkMapHasRegularLocalFibersOfPullback_of_pushout hasRegularLocalFibersOfPushout A B hreg Y₀ f₀ (e.hom y) Q
  refine LocalResolutionPropertyOfCompletion.hasRegularLocalFibers_of_ringEquiv _ _ (RingEquiv.refl _) (asIso (e.hom.stalkMap y)).commRingCatIsoToRingEquiv.symm
    (fun c => ?_) h1
  rw [RingEquiv.eq_symm_apply, Scheme.Hom.stalkMap_comp]
  rfl

end Desingularization.LogResolution.SeparableExtensions.FlatRegularFibers
