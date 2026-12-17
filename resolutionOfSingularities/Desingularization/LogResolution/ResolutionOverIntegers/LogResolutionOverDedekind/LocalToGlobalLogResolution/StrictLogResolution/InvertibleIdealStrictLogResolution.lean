import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictLogResolution.InvertibleOnStrictNormalCrossings
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.StrictNormalCrossingsLocus.LocalLogResolution
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.CompleteLocalLogResolution.InvertibleIdealStalks.InvertibleAt
open AlgebraicGeometry CategoryTheory Desingularization.LogResolution.CharZeroEmbeddedResolution Desingularization.Blowup TopologicalSpace

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings

open Desingularization.LogResolution.ExistenceOfResolution Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution

theorem hasStrictLogResolutionOfInvertibleOnStrictNormalCrossings : HasStrictLogResolutionOfInvertibleOnStrictNormalCrossings.{u} := by
  intro X _ hQE B h
  obtain ⟨J, W, π, h1, h2, h3, h4, hinv⟩ := h
  have hGopen : IsOpen {x : X | AdmissibleModification.IsStrictNormalCrossingsDivisorAt (Scheme.IdealSheafData.vanishingIdeal B) x} :=
    StrictNormalCrossingsReduction.isOpenStrictNormalCrossingsLocusOfQuasiExcellent X X (𝟙 X) hQE B
  refine ⟨J, W, π, h1, h2, h3, h4, fun x hx => hinv x hx, ⟨_, hGopen⟩, rfl, ?_⟩
  exact ElkikReduction.isIso_restrict_of_isInvertibleAt X W π J h2 ⟨_, hGopen⟩ (fun y hy => hinv y hy)

end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.InvertibleOnStrictNormalCrossings
