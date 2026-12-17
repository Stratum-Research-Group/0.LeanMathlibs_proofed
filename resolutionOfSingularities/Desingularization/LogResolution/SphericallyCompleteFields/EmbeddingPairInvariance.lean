import Desingularization.LogResolution.SphericallyCompleteFields.SphericallyCompleteLimitFrame
import Desingularization.LogResolution.SphericallyCompleteFields.FrameApproxOfPairInvariance
import Desingularization.LogResolution.SphericallyCompleteFields.AmalgamationPairInvariance
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

universe u
namespace Desingularization.LogResolution.AdditivePolynomials

theorem approxOfEmbeddingPairInvariant_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    ApproxOfEmbeddingPairInvariant.{u} p :=
  Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows.approxOfEmbeddingPairInvariant_of_amalgamationProperty hAmb hAm

theorem frameApproxOfEmbeddingInvariant_of_amalgamationProperty {p : ℕ} [Fact p.Prime] (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u}) :
    FrameApproxOfEmbeddingInvariant.{u} p :=
  EmbeddingPairRows.frameApproxOfEmbeddingInvariant_of_pairInvariant (approxOfEmbeddingPairInvariant_of_amalgamationProperty hAmb hAm)

theorem existsLimitFrameOfSphComplete : ExistsLimitFrameOfSphComplete.{u} := Desingularization.LogResolution.AdditivePolynomials.EmbeddingPairRows.existsLimitFrameOfSphComplete

end Desingularization.LogResolution.AdditivePolynomials
