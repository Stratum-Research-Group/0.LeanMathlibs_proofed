import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GermBaseDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealTowers
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k : Type u} [CommRing k]

noncomputable def logRatioNorm {j : ℕ} {K' : Type u} [Field K'] [Algebra k K'] (F : EquivariantBoundaryVariety k K' j) (ψn ψd : IdealSheaf k K')
    (Dn Dd : ℕ) (w : LocalSeminorm k K') : ℝ :=
  Real.log (idealNorm F.X ψn w) / Dn - Real.log (idealNorm F.X ψd w) / Dd

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
