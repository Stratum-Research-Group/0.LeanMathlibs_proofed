import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ClosedPolydisc
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc
universe u

theorem map_eq_map_of_mul_eq_one {R L : Type*} [CommRing R] [CommRing L] (e e' : R →+* L) {x y : R} (hxy : x * y = 1)
    (hx : e x = e' x) : e y = e' y := by
  calc e y = e y * (e' x * e' y) := by rw [← map_mul, hxy, map_one, mul_one]
    _ = (e x * e y) * e' y := by rw [hx]; ring
    _ = e' y := by rw [← map_mul, hxy, map_one, one_mul]

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K']

theorem var_mem {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') {R' : Subalgebra k K'} (hR' : R' ∈ X'.F.X)
    (i : Fin l) : X'.v i ∈ R' := by
  obtain ⟨I, -, -, -, hO⟩ := X'.exists_isOpenSubspace_normalizedBlowup
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := hO.1 hR'
  obtain ⟨A, -, -, hsp⟩ := hR
  exact hdom.1 (NormalAffineChart.le_of_mem_spec hsp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints
