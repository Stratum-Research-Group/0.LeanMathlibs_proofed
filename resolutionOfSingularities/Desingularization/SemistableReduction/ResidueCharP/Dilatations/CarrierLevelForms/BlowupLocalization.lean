import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.PowerMultiplierSet
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers
open Desingularization.SemistableReduction.TerminalPresentations Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

lemma isUnitIn_mul {R : Subalgebra vk.integer K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_pow {R : Subalgebra vk.integer K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) :=
  ⟨R.pow_mem hx.1 n, pow_ne_zero n hx.2.1, by rw [← inv_pow]; exact R.pow_mem hx.2.2 n⟩

def saturationByPowers (B : Subalgebra vk.integer K) (v : K) (hv : v ∈ B) : Subalgebra vk.integer K where
  carrier := {w | ∃ m : ℕ, w * v ^ m ∈ B}
  mul_mem' := by
    rintro w w' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have := B.mul_mem hm hm'
    rw [pow_add]; convert this using 1; ring
  add_mem' := by
    rintro w w' ⟨m, hm⟩ ⟨m', hm'⟩
    refine ⟨m + m', ?_⟩
    have := B.add_mem (B.mul_mem hm (B.pow_mem hv m')) (B.mul_mem hm' (B.pow_mem hv m))
    rw [pow_add]; convert this using 1; ring
  algebraMap_mem' r := ⟨0, by rw [pow_zero, mul_one]; exact B.algebraMap_mem r⟩

end Desingularization.SemistableReduction.LevelIdeals.BlowupCharts.PowerMultipliers
