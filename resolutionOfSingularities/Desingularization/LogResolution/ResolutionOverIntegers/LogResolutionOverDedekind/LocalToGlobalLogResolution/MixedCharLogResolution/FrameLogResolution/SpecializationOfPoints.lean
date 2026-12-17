import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.SncCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.ValuativeSeparation

theorem specializes_of_point_le {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]
    (M : FunctionFieldModel S k K) (x y : S) (hle : M.point x ≤ M.point y) : y ⤳ x := by
  obtain ⟨O, hO, hy⟩ := exists_valuation_dominates_point M y
  have hVx : ∀ a, stalkToField M x a ∈ valuationSubringOfSubalgebra O hO := fun a => hy.1 (hle (Algebra.subset_adjoin ⟨a, rfl⟩))
  have hVy : ∀ a, stalkToField M y a ∈ valuationSubringOfSubalgebra O hO := fun a => hy.1 (Algebra.subset_adjoin ⟨a, rfl⟩)
  have := M.sep
  let t : S ⟶ ⊤_ Scheme := M.s ≫ Limits.terminal.from _
  let sq : ValuativeCommSq t :=
    { R := valuationSubringOfSubalgebra O hO, K := K,
      i₁ := Spec.map (functionFieldHom M) ≫ S.fromSpecStalk (genericPoint S),
      i₂ := Limits.terminal.from _,
      commSq := ⟨Limits.terminal.hom_ext _ _⟩ }
  have hu : Subsingleton sq.commSq.LiftStruct := IsSeparated.valuativeCriterion t sq
  let Lx : sq.commSq.LiftStruct := ⟨fromSpecValuationSubring M x _ hVx, specMap_comp_fromSpecValuationSubring M x _ hVx, Limits.terminal.hom_ext _ _⟩
  let Ly : sq.commSq.LiftStruct := ⟨fromSpecValuationSubring M y _ hVy, specMap_comp_fromSpecValuationSubring M y _ hVy, Limits.terminal.hom_ext _ _⟩
  have e : fromSpecValuationSubring M x _ hVx = fromSpecValuationSubring M y _ hVy := congrArg CommSq.LiftStruct.l (Subsingleton.elim Lx Ly)
  have h1 : (fromSpecValuationSubring M x _ hVx).base (IsLocalRing.closedPoint (valuationSubringOfSubalgebra O hO)) = y := by
    rw [e]
    exact fromSpecValuationSubring_closedPoint M y O hO hy hVy
  have hr : (fromSpecValuationSubring M x _ hVx).base (IsLocalRing.closedPoint (valuationSubringOfSubalgebra O hO)) ∈
      Set.range (S.fromSpecStalk x).base := ⟨_, rfl⟩
  rw [Scheme.range_fromSpecStalk, h1] at hr
  exact hr

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncBoundaryTransfer
