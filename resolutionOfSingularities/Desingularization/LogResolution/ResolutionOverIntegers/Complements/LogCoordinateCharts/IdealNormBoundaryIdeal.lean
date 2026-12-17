import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.GenericLocalRingEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.JacobianMinorNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FrobeniusDeterminantCongruence
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CenteredDivisibleLocus
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CoherentIdealSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
open MvPolynomial

theorem aeval_algHom_comp_eq {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {σ : Type*} (ρ : A →ₐ[R] B) (y : σ → A) (G : MvPolynomial σ R) :
    aeval (fun i => ρ (y i)) G = ρ (aeval y G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound
