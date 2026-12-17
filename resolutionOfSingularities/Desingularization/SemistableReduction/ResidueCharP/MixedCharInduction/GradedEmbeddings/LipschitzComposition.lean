import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.LetterInverses
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.PointClass
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.SpecializationLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.WordExtensionSpecialization
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.MoveSystem
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.EntireAdditiveLetter
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
open MvPolynomial
open scoped NNReal

namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding LetterEquivariantLipschitzAnyAlgebra hahnField_sphericallyComplete letterEquivariantLipschitzAnyAlgebra
universe u
namespace LetCAux
open Desingularization.SemistableReduction.TerminalPresentations hiding AbsorbingWords.RealHahnSeriesField
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding LetterEquivariantLipschitzAnyAlgebra hahnField_sphericallyComplete letterEquivariantLipschitzAnyAlgebra
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.IsHenselianFunction

end LetCAux
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.LetterComposition in
theorem letterEquivariantLipschitzComp : LetterEquivariantLipschitzComp.{u} := by
  intro k K κ _ _ _ _ _ _ _ v
  have : CompleteSpace (OfResidueField κ) := SphericallyComplete.completeSpace_of_sphericallyComplete (ofResidueFieldSphericallyComplete κ)
  refine ⟨fun e ℓ => ⟨fun g hg P s hP hs => act_comp_isometric_algEquiv ℓ g hg P s hP hs,
    fun θ P Q s s' h0 h1 hP hQ hs hs' f => norm_act_sub_act_le ℓ θ P Q s s' h0 h1 hP hQ hs hs' f⟩,
    fun e ℓ ℓi hl => ?_⟩
  obtain ⟨Θ, Θi, a, b, c, d⟩ := exists_word_letter_and_inverse e ℓ ℓi hl
  exact ⟨Θ, Θi, a, b, c, fun P s _ _ => d P s⟩

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
