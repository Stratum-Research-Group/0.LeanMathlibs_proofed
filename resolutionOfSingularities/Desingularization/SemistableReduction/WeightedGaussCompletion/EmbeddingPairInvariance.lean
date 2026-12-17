import Desingularization.SemistableReduction.WeightedGaussCompletion.LimitFrame
import Desingularization.SemistableReduction.WeightedGaussCompletion.TriangularFrameInvariance
import Desingularization.SemistableReduction.WeightedGaussCompletion.EmbeddingPairApproximation
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.SemistableReduction.AdditivePolynomials

theorem approxOfEmbeddingPairInvariance_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    ApproxOfEmbeddingPairInvariance.{u} p :=
  Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation.approxOfEmbeddingPairInvariance_of_amalgamationProperty hAmb hAm

theorem triangularFrameInvariance_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    TriangularFrameInvariance.{u} p :=
  TriangularFrameApproximation.triangularFrameInvariance_of_approxOfEmbeddingPairInvariance (approxOfEmbeddingPairInvariance_of_amalgamationProperty hAmb hAm)

theorem existsLimitFrameOfSphComplete : ExistsLimitFrameOfSphComplete.{u} := Desingularization.SemistableReduction.AdditivePolynomials.TriangularFrameApproximation.existsLimitFrameOfSphComplete

end Desingularization.SemistableReduction.AdditivePolynomials
