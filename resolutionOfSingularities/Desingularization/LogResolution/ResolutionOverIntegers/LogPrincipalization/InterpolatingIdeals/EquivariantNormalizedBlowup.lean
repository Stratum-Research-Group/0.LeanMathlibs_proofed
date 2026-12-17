import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.DominationOfPrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableIdealEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

namespace EquivariantBlowup
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem normalizedBlowup_empty (J : IdealSheaf k K') : normalizedBlowup (∅ : PointSpace k K') J = ∅ := by
  ext R
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨_, h, _⟩
  exact h.elim

theorem isOpenSubspace_of_subset {A B C : PointSpace k K'} (h : IsOpenSubspace A B) (hs : A ⊆ C) : IsOpenSubspace A C :=
  ⟨hs, h.2⟩

end EquivariantBlowup
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals
