import Foliation.Compat.Algebra.IdealSheafAndBlowupProperties
import Foliation.Compat.Torification.Torification
import Foliation.Compat.Algebra.TubeTopologyProperties
import Desingularization.SemistableReduction.SncBlowups.JacobianCriterionDefs
import Desingularization.Statements
import Batteries.Tactic.Alias
import Desingularization.PrimeSpanHeight.CoordinateImageSpan
import Desingularization.PrimeSpanHeight.SpanOfRegularParameters
import Desingularization.SemistableReduction.SncBlowups.DerivationSquareNonUnits
import Desingularization.SemistableReduction.SncBlowups.EtaleCoordinateDerivations
import Desingularization.SemistableReduction.SncBlowups.EtaleDerivation
import Desingularization.SemistableReduction.SncBlowups.FaceIndices
import Desingularization.SemistableReduction.SncBlowups.FacePointTranscendence
import Desingularization.SemistableReduction.SncBlowups.FreeChartCoordinates
import Desingularization.SemistableReduction.SncBlowups.LaurentMonomialFactorization
import Desingularization.SemistableReduction.SncBlowups.LogCoordinateMonomials
import Desingularization.SemistableReduction.SncBlowups.ParameterCoordinates
import Desingularization.SemistableReduction.SncBlowups.TaylorDerivation

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.SlicingLemmas
open Desingularization.LogRegularModels Torification Patching Algebra
universe u
section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
def vanishingIdeal (B : Model k K) : IdealSheaf k K := fun R => {f | f ∈ R ∧ ∀ R₁ ∈ B, R ≤ R₁ → f ∈ nonUnits R₁}
end
variable (k : Type u) [Field k]
end Foliation.Compat.SlicingLemmas
