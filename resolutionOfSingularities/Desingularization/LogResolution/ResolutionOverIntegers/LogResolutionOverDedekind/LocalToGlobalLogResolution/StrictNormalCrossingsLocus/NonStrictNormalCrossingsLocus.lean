import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.StrictNormalCrossingsFamilies
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.NonRegularLocusBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.BlowupComp
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsAtOfFamilyAt
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalStrictNormalCrossings.NormalCrossingsOverMaximalIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.NormalizedBlowupComposition.HironakaTheorem
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.SpecIdealSheaf
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace Desingularization.LogResolution.ExistenceOfResolution.BlowupFlatBaseChange

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.NonStrictNormalCrossingsLocus

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.ResolvesByBlowupOfLocalResolution

def nonStrictNormalCrossingsLocus {X X' : Scheme.{u}} (π : X' ⟶ X) (B : Closeds X) : Set X' :=
  {y | ¬ AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal (preimageCloseds π B)) y}

theorem preimageCloseds_comp {X Y W : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ X) (B : Closeds X) :
    preimageCloseds (f ≫ g) B = preimageCloseds f (preimageCloseds g B) := by
  ext w
  simp [preimageCloseds]

theorem isStrictNormalCrossingsDivisorAt_vanishingIdeal_of_not_mem {X : Scheme.{u}} [IsLocallyNoetherian X] (B : Closeds X) (x : X) (hx : x ∉ (B : Set X))
    (hreg : IsRegularLocalRing (X.presheaf.stalk x)) :
    AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x := by
  refine normalCrossingsAtOfFamilyAt X B (fun i : Fin 0 => i.elim0) x
    (MaximalIrreducibleSubsets.isStrictNormalCrossingsFamilyAt_of_forall_not_mem _ x hreg (fun i => i.elim0)) ?_
  refine ⟨⟨(B : Set X)ᶜ, B.isClosed.isOpen_compl⟩, hx, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_iUnion, IsEmpty.exists_iff, false_and, iff_false, not_and]
  intro hy hy'
  exact hy' hy

theorem nonRegularLocus_subset_preimageCloseds {X X' : Scheme.{u}} {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J)
    (B : Closeds X) (hJ : (J.support : Set X) ⊆ B) (hsing : CohenStructureAndGRings.nonRegularLocus X ⊆ B) :
    CohenStructureAndGRings.nonRegularLocus X' ⊆ (preimageCloseds π B : Set X') := by
  intro y hy
  by_contra hyB
  have hyJ : π y ∉ J.support := fun h => hyB (hJ h)
  haveI := isIso_stalkMap_off_center hπ y hyJ
  exact hyB (hsing ((mem_nonRegularLocus_iff_of_isIso π y).mp hy))

theorem interior_preimageCloseds_eq_empty_of_isBlowupAlongIdealSheaf {X X' : Scheme.{u}} [IsReduced X] {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : Desingularization.Blowup.IsBlowupAlongIdealSheaf π J)
    (B : Closeds X) (hint : interior (B : Set X) = ∅) : interior (preimageCloseds π B : Set X') = ∅ := by
  have hD : Dense ((B : Set X)ᶜ) := interior_eq_empty_iff_dense_compl.mp hint
  have := FunctorialResolution.HironakaTheorem.DensePreimageBlowup.dense_preimage_of_isBlowupAlongIdealSheaf π J hπ inferInstance _ hD
  rw [Set.preimage_compl] at this
  exact interior_eq_empty_iff_dense_compl.mpr this

theorem mem_nonStrictNormalCrossingsLocus_of_not_mem_support {X X' X'' : Scheme.{u}} (hI : StrictNormalCrossingsReduction.StrictNormalCrossingsAtIffOfIsIsoStalkMap.{u}) [IsLocallyNoetherian X']
    [IsLocallyNoetherian X''] {π' : X'' ⟶ X'} {J' : X'.IdealSheafData} (hπ' : Desingularization.Blowup.IsBlowupAlongIdealSheaf π' J') (π : X' ⟶ X)
    (B : Closeds X) (w : X'') (hw : w ∈ nonStrictNormalCrossingsLocus (π' ≫ π) B) (hc : π' w ∉ J'.support) : π' w ∈ nonStrictNormalCrossingsLocus π B := by
  haveI := isIso_stalkMap_off_center hπ' w hc
  intro h
  apply hw
  rw [preimageCloseds_comp]
  exact (hI X'' X' π' (preimageCloseds π B) w inferInstance).mpr h

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StrictNormalCrossingsReduction.NonStrictNormalCrossingsLocus
