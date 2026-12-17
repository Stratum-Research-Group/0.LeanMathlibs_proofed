import Foliation.Compat.Torification.LogBlowupsAndTaylorIdeals
import Foliation.Compat.Resolution.ResolutionStatements
import Desingularization.SemistableReduction.GlobalPresentations.Torification
import Desingularization.Statements
import Batteries.Tactic.Alias

set_option autoImplicit false
noncomputable section

end

noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Foliation.Compat.Torification
universe u
variable (k : Type u) [Field k]
section
variable {k} {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
def spaceComap (i : K →ₐ[k] K') (V' : Desingularization.LogRegularModels.Model k K') : Desingularization.LogRegularModels.Model k K := (fun R' => R'.comap i) '' V'
end
def ResolutionOfPrincipalSncModels : Prop := ∀ (n : ℕ),
  (∀ (K : Type u) [Field K] [Algebra k K] (F : Desingularization.LogRegularModels.TorusInvariantPair k K 0), Algebra.trdeg k K ≤ n → ∀ I, F.IsAdmissibleIdeal F.X I →
    ∃ W, F.IsNormalizedBlowupModel W ∧ ∀ R ∈ W, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R ∧ Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X I) R) →
  Resolution.SeparatedResolutionIsoOverRegularLocus k n ∧ Resolution.ProjectiveResolutionIsoOverRegularLocus k n
end Foliation.Compat.Torification
