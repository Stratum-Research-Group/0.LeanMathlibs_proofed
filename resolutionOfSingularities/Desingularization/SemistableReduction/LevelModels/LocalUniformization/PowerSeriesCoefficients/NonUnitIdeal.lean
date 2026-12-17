import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentMonomialTerms
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

def nonUnitIdeal (hb : SpecLocalizationProperties vk) {R' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra R') : Ideal (weightZeroSubalgebra i R') where
  carrier := {a | (a : K') ∈ nonunitsIn R'}
  zero_mem' := zero_mem_nonunitsIn R'
  add_mem' := fun ha hb' => add_mem_nonunitsIn hb hloc ha hb'
  smul_mem' := fun c a ha => by
    show ((c * a : weightZeroSubalgebra i R') : K') ∈ nonunitsIn R'
    push_cast; exact mul_mem_nonunitsIn hb hloc (weightZeroSubalgebra_le R' c.2) ha

theorem nonUnitIdeal_le_jacobson (hb : SpecLocalizationProperties vk) {R' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra R') :
    nonUnitIdeal (i := i) hb hloc ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hxy : ((x * y : weightZeroSubalgebra i R') : K') ∈ nonunitsIn R' := by
    push_cast; rw [mul_comm]; exact mul_mem_nonunitsIn hb hloc (weightZeroSubalgebra_le R' y.2) hx
  have hU : IsUnitIn R' (((x * y + 1 : weightZeroSubalgebra i R') : K')) := by
    rcases hloc _ (R'.neg_mem hxy.1) with h | h
    · exfalso; apply hxy.2
      have hm1 : IsUnitIn R' (-1 : K') := ⟨R'.neg_mem R'.one_mem, by simp, by simpa using R'.neg_mem R'.one_mem⟩
      simpa using isUnitIn_mul h hm1
    · push_cast; simpa [sub_neg_eq_add, add_comm] using h
  have hw0 : HasWeight i (1 : K') 0 ((x * y + 1 : weightZeroSubalgebra i R') : K') := ((mem_weightZeroSubalgebra (μ := (1 : K'))).1 (x * y + 1).2).2
  have hinvA : ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ ∈ weightZeroSubalgebra i R' :=
    (mem_weightZeroSubalgebra (μ := (1 : K'))).2 ⟨hU.2.2, by simpa using hasWeight_inv i hw0⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinvA⟩, Subtype.ext ?_⟩
  show ((x * y + 1 : weightZeroSubalgebra i R') : K') * ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ = 1
  exact mul_inv_cancel₀ hU.2.1

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
