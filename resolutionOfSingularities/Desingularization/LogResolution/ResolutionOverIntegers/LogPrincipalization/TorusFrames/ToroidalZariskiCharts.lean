import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataAtTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution

namespace NonnegOrthant

def nonnegOrthant (r : ℕ) : AddSubmonoid (Fin r → ℤ) where
  carrier := {a | ∀ i, 0 ≤ a i}
  add_mem' := fun {_ _} ha hb i => add_nonneg (ha i) (hb i)
  zero_mem' := fun _ => le_refl _

end NonnegOrthant

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
