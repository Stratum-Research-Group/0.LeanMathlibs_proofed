import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.NextFrameWithOrder
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.CotangentCokernelBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AwayChartCovers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.FormPlusPowIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.FormPlusPowIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open scoped Pointwise
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.formGenerators (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (D : MvPolynomial (Fin (S.N + 1)) Λ) (R : Subalgebra Λ S.K) : Set S.K :=
  {g | ∃ b : Fin (S.N + 1), ∃ x : S.e.η, (x : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D ∧
    (∀ i, ∃ y : S.e.η, (y : S.KY) = S.s i / S.s b ∧ S.e.ρ y ∈ R) ∧ g = S.e.ρ x}

def _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.formIdealSupBoundaryPow (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) (m : ℕ) (D : MvPolynomial (Fin (S.N + 1)) Λ) : IdealSheaf Λ S.K :=
  fun R => spanIn R (formGenerators S D R ∪ idealPow S.F.π m R)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal.chartForm_eq_pow_mul (S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t) {D : MvPolynomial (Fin (S.N + 1)) Λ} {e : ℕ} (hD : D.IsHomogeneous e)
    {b c : Fin (S.N + 1)} {xb xc z : S.e.η}
    (hxb : (xb : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s b) D)
    (hxc : (xc : S.KY) = MvPolynomial.aeval (fun i => S.s i / S.s c) D)
    (hz : (z : S.KY) = S.s b / S.s c) : xc = z ^ e * xb := by
  have hs := S.isOpenInProjectiveSpace.1
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow]
  have hf : (fun i => S.s i / S.s c) = fun i => S.s b / S.s c * (S.s i / S.s b) := by
    funext i; field_simp [hs b, hs c]
  rw [hxc, hxb, hz, ← aeval_mul_of_isHomogeneous hD, hf]

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.FormIdeal
