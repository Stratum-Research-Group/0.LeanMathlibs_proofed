import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.AlgClosedResidueField
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.SectionOfIsometry
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.LeadingTermsIsometry
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.MatchedEmbeddingExtension
import Desingularization.SemistableReduction.ResidueCharP.IsometricEmbeddings.CoefficientCalculus
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
open Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords

theorem existsMatchedIsometricEmbedding_of_matchedEmbeddingExtendsSubring (hb : MatchedEmbeddingExtendsSubring.{u}) : ExistsMatchedIsometricEmbedding.{u} := by
  intro kF κ _ _ D _ ι G c₀ hG
  obtain ⟨s⟩ := existsValueSection kF D
  have hdiv : ∀ g ∈ G, ∀ n : ℕ, 0 < n → ∃ h ∈ G, (n : ℝ) * h = g := fun g hg n hn => by
    obtain ⟨h, hh, h2⟩ := exists_isValue_natCast_mul_eq kF D g ((hG g).1 hg) n hn
    exact ⟨h, (hG h).2 hh, h2⟩
  let 𝒢₀ : Subring (D.F × RealHahnSeriesField κ) := (RingHom.prod c₀.cf (RealHahnSeriesField.C.comp ι)).range
  obtain ⟨j, hj, hj0⟩ := hb kF κ D s ι G ι.fieldRange hdiv (fun g hg => (hG g).2 hg)
    (isAlgClosed_fieldRange_of_isAlgClosed kF κ D ι) (fun a => ⟨a, rfl⟩) 𝒢₀ (by
    rintro _ ⟨c, rfl⟩
    exact coefficientFieldDiagMatched kF κ D s ι G ι.fieldRange.toSubring c₀ (fun a => ⟨a, rfl⟩) c)
  have h3 := isometryOfLeadingTermsMatch_of_zeroAndOneEqSingle zeroAndOneEqSingle kF κ D s ι j fun x => (hj x).1
  exact ⟨s, j, fun x => (hj x).1, h3.1, h3.2, fun c => hj0 _ ⟨c, rfl⟩, fun x => (hj x).2⟩

theorem existsMatchedIsometricEmbedding : ExistsMatchedIsometricEmbedding.{u} := existsMatchedIsometricEmbedding_of_matchedEmbeddingExtendsSubring matchedEmbeddingExtendsSubring

theorem existsSectionOfIsometry : ExistsSectionOfIsometry.{u} := existsSectionOfIsometry_of_singleMulSingle zeroAndOneEqSingle singleMulSingle ordAndLeadingCoeffOfMulAndAdd

end Desingularization.SemistableReduction.LevelIdeals.IsometricHahnEmbedding
