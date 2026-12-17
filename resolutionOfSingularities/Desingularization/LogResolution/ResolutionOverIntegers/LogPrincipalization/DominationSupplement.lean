import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.Domination
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormalizedBlowupSchemeDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkRegularity
import Mathlib.RingTheory.Valuation.LocalSubring
namespace Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominationSupplement
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
section
universe u

section

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.LocalPoints.dominates_refl (A : Subalgebra k K) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.Dominates A A := ⟨le_rfl, subset_rfl⟩

end

end

end

end Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DominationSupplement
