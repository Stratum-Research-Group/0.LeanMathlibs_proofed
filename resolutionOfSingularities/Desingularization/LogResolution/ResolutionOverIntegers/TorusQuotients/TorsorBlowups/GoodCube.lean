import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LevelDataDomination
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SliceLifting Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.PrincipalBoundaryGenerator
universe u

section
variable {k : Type u} [CommRing k]

theorem psj_of_isSeenMonomiallyAt {j : ℕ} {K' : Type u} [Field K'] [Algebra k K'] {F : EquivariantBoundaryVariety k K' j} {I J : IdealSheaf k K'} {w : LocalSeminorm k K'}
    (h : IsSeenMonomiallyAt F I J w) : IsDominatedByMonomials F I J w := by
  obtain ⟨R, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨R, h1, h2, h3⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.GoodCubes
