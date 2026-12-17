import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.IdealSheafSpecialization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.GeneralizationPoint
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.StalkGeneralization
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

namespace GeneralizationPrimeSnc

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem closureOfPoint_point (M : FunctionFieldModel S k K) (y : S) : (closureOfPoint M (M.point y) : Set S) = closure {y} := by
  have hs : {x | M.point x = M.point y} = {y} := by
    ext z
    constructor
    · intro h
      exact FunctionFieldModels.PullbackIdeal.point_injective M h
    · intro h
      rw [Set.mem_singleton_iff.1 h]
      rfl
  show closure {x | M.point x = M.point y} = _
  rw [hs]

theorem mem_closureOfPoint_point_iff (M : FunctionFieldModel S k K) (x y : S) : x ∈ closureOfPoint M (M.point y) ↔ y ⤳ x := by
  show x ∈ (closureOfPoint M (M.point y) : Set S) ↔ _
  rw [closureOfPoint_point, specializes_iff_mem_closure]

theorem specializes_iff_point_le (M : FunctionFieldModel S k K) (x y : S) : y ⤳ x ↔ M.point x ≤ M.point y :=
  ⟨SncBoundaryTransfer.point_le_of_specializes M, SncBoundaryTransfer.specializes_of_point_le M x y⟩

end GeneralizationPrimeSnc

theorem memClosureOfPointIffLe_of_specAxioms (k : Type u) [CommRing k] (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) : MemClosureOfPointIffLe k := by
  intro K _ _ S _ M O hO x
  obtain ⟨y, rfl⟩ := hO
  exact (GeneralizationPrimeSnc.mem_closureOfPoint_point_iff M x y).trans (GeneralizationPrimeSnc.specializes_iff_point_le M x y)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
