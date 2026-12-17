import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.LocalResolutionDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.ReducedOfFlatDomainFiber
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.RegularFlatClosedFiber
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionAtPrimes.CotangentImage
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

theorem flat_specMap (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B] :
    Flat (specMap A B) := by
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact (RingHom.flat_algebraMap_iff).mpr inferInstance

theorem isReducedPullbackOfIsRegularAlgebra_of_stalkMap (hF : StalkMapHasRegularLocalFibersOfPullback.{u}) : IsReducedPullbackOfIsRegularAlgebra.{u} := by
  intro A B _ _ _ _ _ hreg S' b _ hred
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  have : Module.Flat A B := hreg.1
  have : Flat (specMap A B) := flat_specMap A B
  have : ∀ x : ↑(pullback b (specMap A B)),
      _root_.IsReduced ((pullback b (specMap A B)).presheaf.stalk x) := by
    intro x
    refine isReduced_of_flat_of_isDomain_fiber ((pullback.fst b (specMap A B)).stalkMap x).hom (Flat.stalkMap _ x) ?_
    intro Q _ _
    have := hF A B hreg S' b x Q
    infer_instance
  exact isReduced_of_isReduced_stalk _

theorem isRegularStalkPullbackIff_of_stalkMap (hF : StalkMapHasRegularLocalFibersOfPullback.{u}) : IsRegularStalkPullbackIff.{u} := by
  intro A B _ _ _ _ _ hreg S' b _ x
  have : IsLocallyNoetherian S' := LocallyOfFiniteType.isLocallyNoetherian b
  have : Module.Flat A B := hreg.1
  have : Flat (specMap A B) := flat_specMap A B
  set g := pullback.fst b (specMap A B)
  set φ := (g.stalkMap x).hom with hφ
  have hfl : φ.Flat := Flat.stalkMap g x
  have hQ := hF A B hreg S' b x (maximalIdeal ((pullback b (specMap A B)).presheaf.stalk x))
  have hcm : (maximalIdeal ((pullback b (specMap A B)).presheaf.stalk x)).comap φ = maximalIdeal _ :=
    ((local_hom_TFAE φ).out 1 5).mp (inferInstance : IsLocalHom φ)
  rw [hcm] at hQ
  let e := IsLocalization.atUnits ((pullback b (specMap A B)).presheaf.stalk x)
    (maximalIdeal ((pullback b (specMap A B)).presheaf.stalk x)).primeCompl
    (S := Localization.AtPrime (maximalIdeal ((pullback b (specMap A B)).presheaf.stalk x)))
    (fun y hy => (IsUnit.mem_submonoid_iff y).mpr (by by_contra h; exact hy h))
  let := φ.toAlgebra
  have : IsLocalHom (algebraMap (S'.presheaf.stalk (g.base x))
      ((pullback b (specMap A B)).presheaf.stalk x)) :=
    inferInstanceAs (IsLocalHom φ)
  have : Module.Flat (S'.presheaf.stalk (g.base x))
      ((pullback b (specMap A B)).presheaf.stalk x) := hfl
  have hfib : IsRegularLocalRing ((pullback b (specMap A B)).presheaf.stalk x ⧸
      (maximalIdeal (S'.presheaf.stalk (g.base x))).map
        (algebraMap (S'.presheaf.stalk (g.base x)) ((pullback b (specMap A B)).presheaf.stalk x))) := by
    refine IsRegularLocalRing.of_ringEquiv (Ideal.quotientEquiv
      ((maximalIdeal (S'.presheaf.stalk (g.base x))).map φ)
      ((maximalIdeal (S'.presheaf.stalk (g.base x))).map
        ((algebraMap _ (Localization.AtPrime
          (maximalIdeal ((pullback b (specMap A B)).presheaf.stalk x)))).comp φ))
      e.toRingEquiv ?_).symm
    rw [Ideal.map_map]
    congr 1
  exact (FunctorialResolution.regularIffOfFlatRegularClosedFiber _ _ hfib).symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.LocalResolutionPropertyOfCompletion

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem localResolutionPropertyOfCompletion_of_idealSheafDescends (hCF : CompletionIsNoetherianComplete.{u}) (hF : StalkMapHasRegularLocalFibersOfPullback.{u})
    (hID : IdealSheafDescendsAlongCompletion.{u}) : LocalResolutionPropertyOfCompletion.{u} :=
  localResolutionPropertyOfCompletion_of_descent hCF (LocalResolutionPropertyOfCompletion.isRegularStalkPullbackIff_of_stalkMap hF) (LocalResolutionPropertyOfCompletion.isReducedPullbackOfIsRegularAlgebra_of_stalkMap hF) hID

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
