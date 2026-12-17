import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.HomogeneousCubeChartTower
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.SeminormIntegerSubalgebra
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap_iff (ι : K →ₐ[k] K') (S : Subalgebra k K') (x : K) :
    IsUnitIn (S.comap ι) x ↔ IsUnitIn S (ι x) := by
  unfold IsUnitIn
  simp only [Subalgebra.mem_comap, map_inv₀]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (map_ne_zero ι).2 h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun h => h2 (by rw [h, map_zero]), h3⟩

theorem dominates_comap (ι : K →ₐ[k] K') {S₁ S₂ : Subalgebra k K'} (h : Dominates S₁ S₂) :
    Dominates (S₁.comap ι) (S₂.comap ι) := by
  refine ⟨fun x hx => h.1 hx, fun x ⟨hx, hnu⟩ => ?_⟩
  rw [isUnitIn_comap_iff] at hnu
  obtain ⟨h1, h2⟩ := h.2 ⟨hx, hnu⟩
  exact ⟨h1, by rw [isUnitIn_comap_iff]; exact h2⟩

theorem dominates_trans {S₁ S₂ S₃ : Subalgebra k K} (h₁ : Dominates S₁ S₂) (h₂ : Dominates S₂ S₃) :
    Dominates S₁ S₃ :=
  ⟨h₂.1.trans h₁.1, h₂.2.trans h₁.2⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CubeChartTower
