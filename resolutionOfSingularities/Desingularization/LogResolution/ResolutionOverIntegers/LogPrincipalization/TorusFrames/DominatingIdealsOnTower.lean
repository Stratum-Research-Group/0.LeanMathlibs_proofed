import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.DominatingIdealLevels
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.LiesOver
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isSeenMonomiallyAt_of_isDominatedByMonomials {j : ℕ} {F : EquivariantBoundaryVariety k K j} {I J : IdealSheaf k K} {w : LocalSeminorm k K} (h : IsDominatedByMonomials F I J w) : IsSeenMonomiallyAt F I J w := by
  obtain ⟨R, hR, hG, hc, T, hT⟩ := h
  exact ⟨R, ⟨hR, hG⟩, hc, T, hT⟩

theorem faithfulSMul_of_isScalarTower (K' : Type u) [Field K'] [Algebra k K'] [Algebra K K'] [IsScalarTower k K K']
    [FaithfulSMul k K] : FaithfulSMul k K' := by
  rw [faithfulSMul_iff_algebraMap_injective, IsScalarTower.algebraMap_eq k K K', RingHom.coe_comp]
  exact (algebraMap K K').injective.comp ((faithfulSMul_iff_algebraMap_injective k K).1 inferInstance)

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.DominatingIdealsOnTower
