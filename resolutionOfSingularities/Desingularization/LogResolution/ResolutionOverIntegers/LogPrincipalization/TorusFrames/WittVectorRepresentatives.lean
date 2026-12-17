import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalConstancy
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.UntiltPoint
universe u

namespace BaseRestriction
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

lemma dominates_trans {A B C : Subalgebra Λ K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨le_trans h2.1 h1.1, h2.2.trans h1.2⟩

end BaseRestriction
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
