import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsFamilyAtBaseChange
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompletionTensorIdealMap
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.RegularParameterDescent

theorem strictNormalCrossingsFamilyRegularBaseChange : StrictNormalCrossingsFamilyRegularBaseChange.{u} := by
  classical
  intro R O _ _ _ _ _ hreg Y Y' f g h hpb hlft q L y'
  have hA : (algebraMap R O).toAlgebra = ‹Algebra R O› := Algebra.algebra_ext _ _ (fun _ => rfl)
  obtain ⟨hnA, hnB, hflat, hfib⟩ := stalkMap_flat_and_hasRegularLocalFibers_of_isPullback R O (algebraMap R O) (by rw [hA]; exact hreg.1)
    (by rw [hA]; exact hreg.2) Y Y' f g h hpb y'
  let := (g.stalkMap y').hom.toAlgebra
  have : Module.Flat (Y.presheaf.stalk (g.base y')) (Y'.presheaf.stalk y') := hflat
  have : IsLocalHom (algebraMap (Y.presheaf.stalk (g.base y')) (Y'.presheaf.stalk y')) :=
    inferInstanceAs (IsLocalHom (g.stalkMap y').hom)
  have hfib' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.HasRegularLocalFibers
      (algebraMap (Y.presheaf.stalk (g.base y')) (Y'.presheaf.stalk y')) := hfib
  refine ⟨fun hL => ?_, fun hL => ?_⟩
  · obtain ⟨hreg', n', r', e', hr', hI'⟩ := hL
    have hAreg : IsRegularLocalRing (Y.presheaf.stalk (g.base y')) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.regularOfFlatLocalHom _ _ hreg'
    obtain ⟨n, r, e, hr, hI⟩ := exists_isRegularParameterSystem_of_radical_map_eq_span hfib' r' hr' e'
      (fun i => stalkIdeal (Scheme.IdealSheafData.vanishingIdeal (L i.1)) (g.base y'))
      (fun i => stalkIdeal_vanishingIdeal_radical _ _)
      (fun i => (stalkIdeal_vanishingIdeal_preimageCloseds g (L i.1) y').symm.trans (hI' i))
    exact ⟨hAreg, n, r, e, hr, hI⟩
  · obtain ⟨hreg, n, r, e, hr, hI⟩ := hL
    obtain ⟨hB, n', r', e', hr', hrad⟩ := isRegularLocalRing_and_exists_isRegularParameterSystem_map (isRegularLocalRing_closedFiber_of_hasRegularLocalFibers hfib') r hr e
    refine ⟨hB, n', r', e', hr', fun i => ?_⟩
    rw [stalkIdeal_vanishingIdeal_preimageCloseds, hI i]
    exact hrad i

theorem mapMaximalIdealCompletionAndResidueSurjective : MapMaximalIdealCompletionAndResidueSurjective.{u} := by
  intro A _ _ _
  have h1 : Ideal.map (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal A) = maximalIdeal (CohenStructureAndGRings.LocalCompletion A) :=
    AdicCompletion.maximalIdeal_eq_map.symm
  refine ⟨h1, fun y => ?_⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := CohenStructureAndGRings.LocalResolutionPropertyOfCompletion.exists_sub_mem_map_maximalIdeal_pow 1 x
  rw [pow_one, h1] at ha
  exact ⟨a, (Ideal.Quotient.eq.mpr ha).symm⟩

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction
