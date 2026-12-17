import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.MonomialHull
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

variable (k : Type u) [CommRing k]

theorem isMonomiallyBoundedOn_of_isDominatedByMonomials (hNV : NormalizedBlowupIsVariety k) {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {j : ℕ}
    {F : EquivariantBoundaryVariety k K j} {I J : IdealSheaf k K} {V : PointSpace k K} (hl : IsRegularInvariantOpenOfModel F I V) {w : LocalSeminorm k K} (hw : w ∈ F.tube V)
    (h : IsDominatedByMonomials F I J w) : IsMonomiallyBoundedOn F V J w := by
  obtain ⟨-, -, R0, hR0, c0⟩ := hw
  obtain ⟨R, hR, hg, c, T, hT⟩ := h
  have hvar := (hNV K j F F.X I F.var F.inv hl.1.1 hl.1.2.1).1
  have e : R = R0 := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.eq_of_isCentredAt hvar hR (hl.2.1.1 hR0) c c0
  subst e
  exact ⟨R, hR0, hg, c, T, hT⟩

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.InvariantMonomialIdeal
