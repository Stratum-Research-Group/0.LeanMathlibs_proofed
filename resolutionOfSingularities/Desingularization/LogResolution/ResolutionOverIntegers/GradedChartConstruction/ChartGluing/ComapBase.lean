import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.ChartTransitions
import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.ChartGluing.PowerSeriesPartialDerivatives
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.MoveLiftsAndReductions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuationSubalgebras
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates

universe u

namespace BasePoint
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isUnitIn_comapBase_iff {R' : Subalgebra k K'} {x : K} : IsUnitIn (comapBase (K := K) R') x ↔ IsUnitIn R' (algebraMap K K' x) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simpa using h), ?_⟩
    have : algebraMap K K' x⁻¹ ∈ R' := h3
    rwa [map_inv₀] at this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
    show algebraMap K K' x⁻¹ ∈ R'
    rwa [map_inv₀]

theorem isLocalSubalgebra_comapBase {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (comapBase (K := K) R') := by
  intro x hx
  rcases h _ hx with h1 | h1
  · exact Or.inl (isUnitIn_comapBase_iff.2 h1)
  · exact Or.inr (isUnitIn_comapBase_iff.2 (by rwa [map_sub, map_one]))

end

theorem mem_spanIn_singleton_iff {k L : Type u} [CommRing k] [Field L] [Algebra k L] {R : Subalgebra k L} {x g : L} :
    x ∈ spanIn R {g} ↔ ∃ c ∈ R, x = c * g := by
  change x ∈ Submodule.span R {g} ↔ _
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, rfl⟩

theorem dominates_trans {k L : Type u} [CommRing k] [Field L] [Algebra k L] {A B C : Subalgebra k L}
    (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

end BasePoint

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.ChartLiftEstimates
