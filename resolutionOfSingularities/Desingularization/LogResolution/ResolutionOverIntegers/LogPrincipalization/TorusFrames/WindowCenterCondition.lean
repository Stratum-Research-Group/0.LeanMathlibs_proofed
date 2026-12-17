import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LogBlowupTower
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.PrincipalizingTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace WindowProperty
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.LogBlowupTower

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_eq_empty {L : Type u} [Field L] [Algebra k L] {W : PointSpace k L} (h : ¬ W.Nonempty) (J : IdealSheaf k L) :
    normalizedBlowup W J = ∅ := by
  ext R
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨R₀, hR₀, -⟩
  exact h ⟨R₀, hR₀⟩

end

end WindowProperty
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
