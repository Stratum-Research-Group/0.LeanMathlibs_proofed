import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.GroundedLetters
namespace Desingularization.LogResolution.AdditiveActions
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords
universe u

theorem existsInverseAdditiveLetterPair_of_commutingAction (hCommutingAction : ExistsAdditiveActionCommutingWithMoves.{u, u, 0}) (hS : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.ExistsExtensionWithGroundedLetters.{u, 0})
    (hP : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.FamiliesHaveHenselPresentation.{u}) (hL : LettersEquivariantLipschitzComposable.{u}) (hB : HahnFieldIsLargeComplete.{u}) : ExistsInverseAdditiveLetterPair.{u} :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding.existsInverseAdditiveLetterPair_of_familiesHaveHenselPresentation hCommutingAction hL hB hS hP

end Desingularization.LogResolution.AdditiveActions
