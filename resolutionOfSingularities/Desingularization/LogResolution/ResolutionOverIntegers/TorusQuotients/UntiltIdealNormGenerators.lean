import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.OpenAndClosedMoves
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryNormBound
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AdmissiblePullToExtension
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem map_mem_spanIn_image_of_le_comapBase {R₀ : Subalgebra k K} {R₁ : Subalgebra k K'} (h : R₀ ≤ comapBase (K := K) R₁) {S₀ : Set K} :
    ∀ g ∈ spanIn R₀ S₀, algebraMap K K' g ∈ spanIn R₁ ((algebraMap K K') '' S₀) := by
  intro g hg
  change g ∈ Submodule.span R₀ S₀ at hg
  change algebraMap K K' g ∈ Submodule.span R₁ ((algebraMap K K') '' S₀)
  induction hg using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
      have ha : algebraMap K K' (a : K) ∈ R₁ := by
        have := h a.2; simpa [comapBase] using this
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
      have : algebraMap K K' (a : K) * algebraMap K K' x = (⟨_, ha⟩ : R₁) • algebraMap K K' x := by
        rw [Subalgebra.smul_def, smul_eq_mul]
      rw [this]; exact Submodule.smul_mem _ _ hx

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma
