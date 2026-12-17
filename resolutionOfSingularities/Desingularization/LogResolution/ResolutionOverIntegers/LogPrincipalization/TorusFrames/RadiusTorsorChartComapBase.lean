import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.ToricDataAtTorsorBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.TorsorCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
universe u

namespace RadiusTorsorChartPoint

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem dominates_trans {R R' R'' : Subalgebra k K} (h1 : Dominates R'' R') (h2 : Dominates R' R) : Dominates R'' R :=
  ⟨h2.1.trans h1.1, fun _ hx => h1.2 (h2.2 hx)⟩

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem isValuationSubalgebra_comapBase {W' : Subalgebra k K'} (h : ∀ x : K', x ∈ W' ∨ x⁻¹ ∈ W') :
    IsValuationSubalgebra (comapBase (K := K) W') := by
  intro x
  rcases h (algebraMap K K' x) with h1 | h1
  · exact Or.inl h1
  · right
    show algebraMap K K' x⁻¹ ∈ W'
    rw [map_inv₀]
    exact h1

theorem map_le_of_le_comapBase {z : Subalgebra k K} {R : Subalgebra k K'} (h : z ≤ comapBase (K := K) R) :
    z.map (IsScalarTower.toAlgHom k K K') ≤ R := by
  rintro _ ⟨x, hx, rfl⟩
  exact h hx

end

end RadiusTorsorChartPoint
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
