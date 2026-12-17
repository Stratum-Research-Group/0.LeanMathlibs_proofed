import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorusFrameDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominationAndHull
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalOfMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHull
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization

namespace SpanBounds

theorem exists_minimalElements_le {r : ℕ} {E : Set (Fin r → ℕ)} {a : Fin r → ℕ} (ha : a ∈ E) :
    ∃ b ∈ minimalElements E, b ≤ a := by
  obtain ⟨b, ⟨hbE, hba⟩, hmin⟩ :=
    WellFounded.has_min (wellFounded_lt (α := Fin r → ℕ)) {b | b ∈ E ∧ b ≤ a} ⟨a, ha, le_rfl⟩
  refine ⟨b, ⟨hbE, fun c hc hcb => ?_⟩, hba⟩
  by_contra hne
  exact hmin c ⟨hc, le_trans hcb hba⟩ (lt_of_le_of_ne hcb hne)

end SpanBounds

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
