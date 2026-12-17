import Desingularization.LogResolution.LocalPrincipalization.SncPrincipalization
namespace Desingularization.LogResolution.Patching.ResolutionConditions
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels
universe u
variable (k : Type u) [Field k]
def InvariantInterClosed : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (j : ℕ) (G : Desingularization.LogRegularModels.TorusGrading k K j) (V V' : Desingularization.LogRegularModels.Model k K),
  G.IsCoveredByInvariantCharts V → G.IsCoveredByInvariantCharts V' → G.IsCoveredByInvariantCharts (V ∩ V')
end Desingularization.LogResolution.Patching.ResolutionConditions
