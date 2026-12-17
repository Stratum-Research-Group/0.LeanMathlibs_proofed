import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DivisibleLocusDefs
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace NormalizationAtCenters

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem mem_piece_zero (G : TorusGrading k K 0) (x : K) : x ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have hsup : (⨆ l, G.pc l) = G.pc 0 :=
    le_antisymm (iSup_le fun l => by rw [Subsingleton.elim l 0]) (le_iSup G.pc 0)
  rw [hsup] at ha hb
  have h2 := G.mul 0 (-0) a b⁻¹ ha (G.inv 0 b hb)
  simpa [div_eq_mul_inv] using h2

theorem isCoveredByHomogeneousCharts_zero (G : TorusGrading k K 0) {V : PointSpace k K}
    (h : ∀ R ∈ V, ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V) : G.IsCoveredByHomogeneousCharts V := by
  intro R hR
  obtain ⟨A, hA, hRA, hAV⟩ := h R hR
  refine ⟨A, hA, ?_, hRA, hAV⟩
  intro x hx
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_inf.mpr ⟨mem_piece_zero G x, hx⟩)
end

end NormalizationAtCenters

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
