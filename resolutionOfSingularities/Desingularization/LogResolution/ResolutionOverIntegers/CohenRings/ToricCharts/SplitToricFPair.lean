import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.FaceChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.FaceRetraction

abbrev trivialMonoid : AddSubmonoid (Fin 0 → ℤ) := ⊤

theorem isToric_trivialMonoid : IsToric trivialMonoid := by
  refine ⟨⟨{0}, ?_⟩, fun _ _ _ _ => AddSubmonoid.mem_top _, ?_⟩
  · refine eq_top_iff.mpr fun x _ => ?_
    rw [Subsingleton.elim x 0]
    exact AddSubsemigroup.subset_closure (by simp)
  · exact eq_top_iff.mpr fun x _ => AddSubgroup.subset_closure (AddSubmonoid.mem_top x)

section
variable {r r' f : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {Qb : AddSubmonoid (Fin r' → ℤ)}

namespace FaceRetraction

def inrHom (e : (Fin f → ℤ) × Qb ≃+ Q) : Qb →+ Q := e.toAddMonoidHom.comp (AddMonoidHom.inr _ _)

end FaceRetraction
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
