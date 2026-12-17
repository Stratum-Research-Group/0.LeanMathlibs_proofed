import Desingularization.WeakFactorization.ChamberCharts.OverPoint.WallExponentsAtPoints
import Desingularization.WeakFactorization.WallCharts.ToricLogCharts.PrimeParameters
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.ToricTowers

universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (Ch : ToricChart k K) (Inv : Finset (Fin Ch.dim))
  (κ1 : Fin Ch.dim → ℤ)

noncomputable def freeIndices : Finset (Fin Ch.dim) := by
  classical exact Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numPolynomialCoords ∧ j ∉ Inv)

noncomputable def boundaryIndices : Finset (Fin Ch.dim) := by
  classical exact Finset.univ.filter (fun j : Fin Ch.dim => (j : ℕ) < Ch.numBoundaryCoords ∧ j ∉ Inv)

noncomputable def interiorIndices : Finset (Fin Ch.dim) := by
  classical exact Finset.univ.filter (fun j : Fin Ch.dim => Ch.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < Ch.numPolynomialCoords ∧ j ∉ Inv)

variable {Ch Inv} in
theorem mem_freeIndices {j : Fin Ch.dim} : j ∈ freeIndices Ch Inv ↔ (j : ℕ) < Ch.numPolynomialCoords ∧ j ∉ Inv := by
  simp only [freeIndices, Finset.mem_filter, Finset.mem_univ, true_and]
variable {Ch Inv} in
theorem mem_boundaryIndices {j : Fin Ch.dim} : j ∈ boundaryIndices Ch Inv ↔ (j : ℕ) < Ch.numBoundaryCoords ∧ j ∉ Inv := by
  simp only [boundaryIndices, Finset.mem_filter, Finset.mem_univ, true_and]
variable {Ch Inv} in
theorem mem_interiorIndices {j : Fin Ch.dim} : j ∈ interiorIndices Ch Inv ↔ Ch.numBoundaryCoords ≤ (j : ℕ) ∧ (j : ℕ) < Ch.numPolynomialCoords ∧ j ∉ Inv := by
  simp only [interiorIndices, Finset.mem_filter, Finset.mem_univ, true_and]

def weightZeroVector (j : Fin Ch.dim) : Fin Ch.dim → ℤ := Pi.single j 1 - Ch.coordWeight j • κ1

def unitLattice : Submodule ℤ (Fin Ch.dim → ℤ) where
  carrier := {m | Ch.weight m = 0 ∧ ∀ j ∈ freeIndices Ch Inv, m j = 0}
  add_mem' := fun {a b} ha hb => ⟨by rw [Desingularization.WeakFactorization.ChamberResolution.weight_add, ha.1, hb.1, add_zero],
    fun j hj => by rw [Pi.add_apply, ha.2 j hj, hb.2 j hj, add_zero]⟩
  zero_mem' := ⟨by unfold ToricChart.weight; exact map_zero _, fun j _ => rfl⟩
  smul_mem' := fun c x hx => ⟨by rw [Desingularization.WeakFactorization.ChamberResolution.weight_zsmul, hx.1, mul_zero],
    fun j hj => by rw [Pi.smul_apply, hx.2 j hj, smul_zero]⟩

noncomputable def pidBasis := Submodule.basisOfPid (Pi.basisFun ℤ (Fin Ch.dim)) (unitLattice Ch Inv)

noncomputable def unitLatticeRank : ℕ := (pidBasis Ch Inv).1

noncomputable def unitLatticeBasis : Module.Basis (Fin (unitLatticeRank Ch Inv)) ℤ (unitLattice Ch Inv) := (pidBasis Ch Inv).2

noncomputable def unitLatticeMap : (Fin Ch.dim → ℤ) →ₗ[ℤ] (Fin Ch.dim → ℤ) :=
  LinearMap.id - ∑ j ∈ freeIndices Ch Inv, (LinearMap.proj j).smulRight (weightZeroVector Ch κ1 j) -
    (Ch.weightHom.toIntLinearMap).smulRight κ1

variable {Ch Inv κ1}
variable (hκ0 : ∀ j ∈ freeIndices Ch Inv, κ1 j = 0) (hw : Ch.weight κ1 = 1)
include hκ0

theorem weightZeroVector_apply {j i : Fin Ch.dim} (hi : i ∈ freeIndices Ch Inv) : weightZeroVector Ch κ1 j i = if i = j then 1 else 0 := by
  have h0 : κ1 i = 0 := hκ0 i hi
  simp only [weightZeroVector, Pi.sub_apply, Pi.smul_apply, h0, smul_zero, sub_zero, Pi.single_apply]

include hw

theorem weight_weightZeroVector (j : Fin Ch.dim) : Ch.weight (weightZeroVector Ch κ1 j) = 0 := by
  have hsub : ∀ a b : Fin Ch.dim → ℤ, Ch.weight (a - b) = Ch.weight a - Ch.weight b := fun a b =>
    map_sub Ch.weightHom a b
  rw [weightZeroVector, hsub, Desingularization.WeakFactorization.ChamberResolution.weight_single,
    Desingularization.WeakFactorization.ChamberResolution.weight_zsmul, hw, mul_one, sub_self]

theorem unitLatticeMap_apply (m : Fin Ch.dim → ℤ) :
    unitLatticeMap Ch Inv κ1 m = m - ∑ j ∈ freeIndices Ch Inv, m j • weightZeroVector Ch κ1 j - Ch.weight m • κ1 := by
  simp only [unitLatticeMap, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  rfl

theorem unitLatticeMap_mem (m : Fin Ch.dim → ℤ) : unitLatticeMap Ch Inv κ1 m ∈ unitLattice Ch Inv := by
  rw [unitLatticeMap_apply hκ0 hw]
  have hsub : ∀ a b : Fin Ch.dim → ℤ, Ch.weight (a - b) = Ch.weight a - Ch.weight b := fun a b =>
    map_sub Ch.weightHom a b
  have hsum : ∀ (s : Finset (Fin Ch.dim)) (f : Fin Ch.dim → Fin Ch.dim → ℤ),
      Ch.weight (∑ j ∈ s, f j) = ∑ j ∈ s, Ch.weight (f j) := fun s f => map_sum Ch.weightHom f s
  refine ⟨?_, fun i hi => ?_⟩
  · rw [hsub, hsub, hsum, Desingularization.WeakFactorization.ChamberResolution.weight_zsmul, hw, mul_one]
    simp only [Desingularization.WeakFactorization.ChamberResolution.weight_zsmul,
      weight_weightZeroVector hκ0 hw, mul_zero, Finset.sum_const_zero, sub_zero, sub_self]
  · simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, weightZeroVector_apply hκ0 hi,
      hκ0 i hi, smul_eq_mul, mul_zero, sub_zero, mul_ite, mul_one, Finset.sum_ite_eq, hi, if_true,
      sub_self]

noncomputable def unitLatticeProj : (Fin Ch.dim → ℤ) →ₗ[ℤ] unitLattice Ch Inv := LinearMap.codRestrict _ (unitLatticeMap Ch Inv κ1) (unitLatticeMap_mem hκ0 hw)

theorem coe_unitLatticeProj (m : Fin Ch.dim → ℤ) : (unitLatticeProj hκ0 hw m : Fin Ch.dim → ℤ) = unitLatticeMap Ch Inv κ1 m := rfl

theorem unitLatticeMap_weightZeroVector {j : Fin Ch.dim} (hj : j ∈ freeIndices Ch Inv) : unitLatticeMap Ch Inv κ1 (weightZeroVector Ch κ1 j) = 0 := by
  rw [unitLatticeMap_apply hκ0 hw, weight_weightZeroVector hκ0 hw, zero_smul, sub_zero]
  have hsum : ∑ i ∈ freeIndices Ch Inv, weightZeroVector Ch κ1 j i • weightZeroVector Ch κ1 i =
      weightZeroVector Ch κ1 j := by
    rw [Finset.sum_congr rfl (fun i hi => by rw [weightZeroVector_apply hκ0 hi])]
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', hj, if_true]
  rw [hsum, sub_self]

theorem unitLatticeMap_of_mem {x : Fin Ch.dim → ℤ} (hx : x ∈ unitLattice Ch Inv) : unitLatticeMap Ch Inv κ1 x = x := by
  obtain ⟨hx0, hxf⟩ := hx
  rw [unitLatticeMap_apply hκ0 hw, hx0, zero_smul, sub_zero,
    Finset.sum_congr rfl (fun j hj => by rw [hxf j hj, zero_smul]), Finset.sum_const_zero, sub_zero]

end Desingularization.WeakFactorization.ChamberCharts.WeightZeroBasis
