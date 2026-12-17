import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.AutomorphismMovingCoefficient
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.TeichmullerCoefficients
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.GroupMovingSeries
import Desingularization.SemistableReduction.ResidueCharP.MixedCharInduction.GradedEmbeddings.CoefficientAutomorphism
open Desingularization.SemistableReduction.LevelIdeals.TeichmullerExpansion
namespace Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
open Desingularization.SemistableReduction.TerminalPresentations
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords hiding RealHahnSeriesField RealHahnSeriesField.coeff_sub RealHahnSeriesField.exp_le_norm_of_coeff_ne_zero RealHahnSeriesField.ext RealHahnSeriesField.map RealHahnSeriesField.mk RealHahnSeriesField.norm_lt_exp_iff ExistsAutMovingCoeffTwoGrounds CoeffsInBaseField hahnField_isAlgClosed hahnField_sphericallyComplete existsAutMovingCoeffTwoGrounds_of_extendsNearIdentity
universe u v

theorem existsGroupElementMovingSeries_of_extendsNearIdentityEmbedding (hExtendsNearIdentityEmbedding : ExtendsNearIdentityEmbedding.{v}) : ExistsGroupElementMovingSeries.{u, v} := by
  intro k₀ k κ _ _ _ _ _ _ _ hT A _ b b' γ hγ hlt hb'
  obtain ⟨ρ, hρ, hb, hfix⟩ := TeichmullerSeries.pAdicHahnSeriesFieldProperties.move hExtendsNearIdentityEmbedding _ _ TeichmullerSeries.Parameters.e_pos κ A.toSubfield b b' γ
    (inferInstanceAs (IsAlgClosed A)) hγ hlt hb'
  have hfix' : ∀ c : OfResidueField κ, (∀ δ, c.coeff δ ∈ A) → ρ c = c :=
    fun c hc => hfix c fun g => ⟨hc g, fun _ => trivial⟩
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) fun a => hfix' _ fun δ => ?_, hρ, hb, hfix'⟩
  obtain ⟨c, hc⟩ := hT.coef a δ
  rw [← hc]
  exact A.algebraMap_mem c

end Desingularization.SemistableReduction.MixedCharacteristicReduction.LetterWord
