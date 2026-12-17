import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.RadiusTorsorData
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricResolution
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BlowupModelAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.CubeOfChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.CubeHomogeneousCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.CubeLogBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem normalizedBlowup_subset_normalizedBlowup {W V : PointSpace k K} {m m' : IdealSheaf k K} (hWV : W ⊆ V) (h : ∀ R ∈ W, m' R = m R) :
    normalizedBlowup W m ⊆ normalizedBlowup V m' := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, hspec, hd⟩
  exact ⟨R, hWV hR, j, by rw [h R hR]; exact hj, hj0, A, by rw [h R hR]; exact hA, hspec, hd⟩

theorem dominates_trans {R R₁ R₀ : Subalgebra k K} (h₁ : Dominates R R₁) (h₀ : Dominates R₁ R₀) :
    Dominates R R₀ :=
  ⟨h₀.1.trans h₁.1, h₀.2.trans h₁.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.CubeLogBlowup
