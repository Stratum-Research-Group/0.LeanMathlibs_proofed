import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.PrincipalPullback
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.StableBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.MonomialBoundedness Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.PrincipalAtCenter
universe u

section
variable {Λ : Type u} [CommRing Λ] {K : Type u} [Field K] [Algebra Λ K]

theorem isMonomiallyBoundedAt_of_isMonomiallyBoundedOn {F : EquivariantBoundaryVariety Λ K 0} {s : StableModel F} {V : PointSpace Λ K} {J : IdealSheaf Λ K} {w : NormSphere F}
    (hV : V ⊆ normalizedBlowup F.X s.1) (h : IsMonomiallyBoundedOn F V J w.1) : IsMonomiallyBoundedAt s J w := by
  obtain ⟨R, hR, hg, c, T, hT⟩ := h
  exact ⟨R, ⟨hV hR, hg⟩, c, T, hT⟩

theorem isDominatedByMonomials_of_isMonomiallyBoundedAt {F : EquivariantBoundaryVariety Λ K 0} {s : StableModel F} {J : IdealSheaf Λ K} {w : NormSphere F} (h : IsMonomiallyBoundedAt s J w) : IsDominatedByMonomials F s.1 J w.1 := by
  obtain ⟨R, ⟨hR, hg⟩, c, T, hT⟩ := h
  exact ⟨R, hR, hg, c, T, hT⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.MutualBoundedness
