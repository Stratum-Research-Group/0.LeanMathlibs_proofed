import Desingularization.WeakFactorization.LogChartChanges.ExponentChange
import Desingularization.Statements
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
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

theorem prod_zpow_eq_zpow_sum {ι G : Type*} [CommGroup G] (s : Finset ι) (f : ι → ℤ) (a : G) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add]

def pivotExponentEquiv {r : ℕ} (i0 : Fin r) (S' : Finset (Fin r)) (hi0 : i0 ∉ S') : (Fin r → ℤ) ≃+ (Fin r → ℤ) where
  toFun b := fun j => b j - if j = i0 then ∑ i ∈ S', b i else 0
  invFun b := fun j => b j + if j = i0 then ∑ i ∈ S', b i else 0
  left_inv b := by
    have hs : ∑ i ∈ S', (b i - if i = i0 then ∑ l ∈ S', b l else 0) = ∑ i ∈ S', b i :=
      Finset.sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hi0)]; ring
    funext j
    simp only [hs]
    split_ifs <;> ring
  right_inv b := by
    have hs : ∑ i ∈ S', (b i + if i = i0 then ∑ l ∈ S', b l else 0) = ∑ i ∈ S', b i :=
      Finset.sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hi0)]; ring
    funext j
    simp only [hs]
    split_ifs <;> ring
  map_add' a b := by
    funext j
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    split_ifs <;> ring

theorem pivotExponentEquiv_apply {r : ℕ} (i0 : Fin r) (S' : Finset (Fin r)) (hi0 : i0 ∉ S') (b : Fin r → ℤ) (j : Fin r) :
    pivotExponentEquiv i0 S' hi0 b j = b j - if j = i0 then ∑ i ∈ S', b i else 0 := rfl

theorem pivotExponentEquiv_symm_apply {r : ℕ} (i0 : Fin r) (S' : Finset (Fin r)) (hi0 : i0 ∉ S') (b : Fin r → ℤ) (j : Fin r) :
    (pivotExponentEquiv i0 S' hi0).symm b j = b j + if j = i0 then ∑ i ∈ S', b i else 0 := rfl

def pivotCoordinates {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (i0 : Fin r) (S' : Finset (Fin r)) : Fin r → Kˣ :=
  fun j => if j ∈ S' then e j * (e i0)⁻¹ else e j

theorem laurentMonomial_pivotCoordinates {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (i0 : Fin r) (S' : Finset (Fin r))
    (hi0 : i0 ∉ S') (b : Fin r → ℤ) : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (pivotCoordinates e i0 S') b = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (pivotExponentEquiv i0 S' hi0 b) := by
  classical
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  congr 1
  have hL : ∏ j, pivotCoordinates e i0 S' j ^ b j
      = (∏ j, e j ^ b j) * (∏ j, e i0 ^ (if j ∈ S' then b j else 0))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    unfold pivotCoordinates
    split_ifs <;> simp [mul_zpow, inv_zpow]
  have hR : ∏ j, e j ^ (pivotExponentEquiv i0 S' hi0 b) j
      = (∏ j, e j ^ b j) * (∏ j, e j ^ (if j = i0 then ∑ i ∈ S', b i else 0))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [pivotExponentEquiv_apply, zpow_sub]
  rw [hL, hR, prod_zpow_eq_zpow_sum, Finset.sum_ite_mem, Finset.univ_inter]
  congr 2
  rw [Fintype.prod_eq_single i0 (fun j hj => by rw [if_neg hj, zpow_zero]), if_pos rfl]
end Desingularization.WeakFactorization.LogChartChanges
