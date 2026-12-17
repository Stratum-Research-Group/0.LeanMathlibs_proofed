import Desingularization.SemistableReduction.SeriesFamilies.LogMonomialNonUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'}

def nonUnitsIdeal (hb : SubalgebraSpectrumProperties k) {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') : Ideal (weightZeroSubalgebra i R') where
  carrier := {a | (a : K') ∈ Desingularization.LogRegularModels.nonUnits R'}
  zero_mem' := zero_mem_nonUnits R'
  add_mem' := fun ha hb' => add_mem_nonUnits hb hloc ha hb'
  smul_mem' := fun c a ha => by
    show ((c * a : weightZeroSubalgebra i R') : K') ∈ Desingularization.LogRegularModels.nonUnits R'
    push_cast; exact mul_mem_nonUnits hb hloc (weightZeroSubalgebra_le R' c.2) ha

theorem nonUnitsIdeal_le_jacobson (hb : SubalgebraSpectrumProperties k) {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') :
    nonUnitsIdeal (i := i) hb hloc ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hxy : ((x * y : weightZeroSubalgebra i R') : K') ∈ Desingularization.LogRegularModels.nonUnits R' := by
    push_cast
    rw [mul_comm]
    exact mul_mem_nonUnits hb hloc (weightZeroSubalgebra_le R' y.2) hx
  have hU : Desingularization.LogRegularModels.IsUnitIn R' (((x * y + 1 : weightZeroSubalgebra i R') : K')) := by
    rcases hloc _ (R'.neg_mem hxy.1) with h | h
    · exfalso
      apply hxy.2
      have hm1 : Desingularization.LogRegularModels.IsUnitIn R' (-1 : K') :=
        ⟨R'.neg_mem R'.one_mem, by simp, by simpa using R'.neg_mem R'.one_mem⟩
      simpa using isUnitIn_mul h hm1
    · push_cast
      simpa [sub_neg_eq_add, add_comm] using h
  have hw0 : HasMuWeight i (1 : K') 0 ((x * y + 1 : weightZeroSubalgebra i R') : K') :=
    ((mem_weightZeroSubalgebra_iff (μ := (1 : K'))).1 (x * y + 1).2).2
  have hinvA : ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ ∈ weightZeroSubalgebra i R' :=
    (mem_weightZeroSubalgebra_iff (μ := (1 : K'))).2 ⟨hU.2.2, by simpa using hasMuWeight_inv i hw0⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinvA⟩, Subtype.ext ?_⟩
  show ((x * y + 1 : weightZeroSubalgebra i R') : K') * ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ = 1
  exact mul_inv_cancel₀ hU.2.1

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
