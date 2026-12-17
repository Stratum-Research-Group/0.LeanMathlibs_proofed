import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.DivisorOfMonomial
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapMonomialDivisors
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace MonomialCoefficients
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_one (R : Subalgebra k K) {σ : Type} : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_one_add_X (R : Subalgebra k K) {σ : Type} (j : σ) :
    HasCoeffsIn (R : Set K) (1 + X j : MvPowerSeries σ K) := by
  classical
  intro d
  rw [map_add, coeff_one, coeff_X]
  split_ifs <;> simp [R.one_mem, R.zero_mem, R.add_mem]

def unitsWithCoeffsIn (R : Subalgebra k K) (σ : Type) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {u | HasCoeffsIn (R : Set K) (u : MvPowerSeries σ K) ∧ HasCoeffsIn (R : Set K) ((u⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)}
  mul_mem' := by
    intro a b ha hb
    refine ⟨?_, ?_⟩
    · rw [Units.val_mul]; exact CoefficientLifts.hasCoeffsIn_mul R ha.1 hb.1
    · rw [mul_inv_rev, Units.val_mul]; exact CoefficientLifts.hasCoeffsIn_mul R hb.2 ha.2
  one_mem' := by
    refine ⟨?_, ?_⟩
    · rw [Units.val_one]; exact hasCoeffsIn_one R
    · rw [inv_one, Units.val_one]; exact hasCoeffsIn_one R
  inv_mem' := by
    intro a ha
    exact ⟨ha.2, by rw [inv_inv]; exact ha.1⟩

theorem isUnit_one_add_X {σ : Type} (j : σ) : IsUnit (1 + X j : MvPowerSeries σ K) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff]
  simp

theorem unit_one_add_X_mem_unitsWithCoeffsIn (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (R : Subalgebra k K) {σ : Type} (j : σ) :
    (isUnit_one_add_X (K := K) j).unit ∈ unitsWithCoeffsIn R σ := by
  refine ⟨?_, ?_⟩
  · rw [IsUnit.unit_spec]; exact hasCoeffsIn_one_add_X R j
  · have hc : IsUnitIn R (constantCoeff (1 + X j : MvPowerSeries σ K)) := by
      simp only [map_add, map_one, constantCoeff_X, add_zero]
      exact ⟨R.one_mem, one_ne_zero, by simp [R.one_mem]⟩
    obtain ⟨h1, h2⟩ := hSA.coefIn_inv (hasCoeffsIn_one_add_X R j) hc
    have e : (((isUnit_one_add_X (K := K) j).unit⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) =
        (1 + X j : MvPowerSeries σ K)⁻¹ :=
      Units.inv_eq_of_mul_eq_one_right (by rw [IsUnit.unit_spec]; exact h2)
    rw [e]; exact h1

theorem exists_map_laurentMonomial_eq_C_mul (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (R : Subalgebra k K) {σ : Type} {r : ℕ}
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (e : Fin r → Kˣ) (j : Fin r → σ)
    (hτ : ∀ i, τ (e i) = C (e i : K) * (1 + X (j i))) (a : Fin r → ℤ) :
    ∃ U, HasCoeffsIn (R : Set K) U ∧ τ (laurentMonomial e a) = C (laurentMonomial e a) * U := by
  let W : Fin r → (MvPowerSeries σ K)ˣ := fun i => (isUnit_one_add_X (K := K) (j i)).unit
  let φ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map τ.toRingHom.toMonoidHom
  let ψ : Kˣ →* (MvPowerSeries σ K)ˣ := Units.map (C : K →+* MvPowerSeries σ K).toMonoidHom
  have hφ : ∀ i, φ (e i) = ψ (e i) * W i := by
    intro i; ext1; simp [φ, ψ, W, hτ]
  refine ⟨((∏ i, W i ^ a i : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K), ?_, ?_⟩
  · exact (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (unit_one_add_X_mem_unitsWithCoeffsIn hSA R (j i)) _).1
  · have h1 : τ (laurentMonomial e a) = ((φ (∏ i, e i ^ a i)) : MvPowerSeries σ K) := rfl
    have h2 : C (laurentMonomial e a) = ((ψ (∏ i, e i ^ a i)) : MvPowerSeries σ K) := rfl
    rw [h1, h2, ← Units.val_mul, map_prod, map_prod]
    congr 1
    simp_rw [map_zpow, hφ, mul_zpow]
    rw [Finset.prod_mul_distrib]

theorem hasCoeffsIn_spanIn_C (R : Subalgebra k K) {σ : Type} (g : K) :
    HasCoeffsIn (spanIn R {g}) (C g : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact Submodule.subset_span rfl
  · exact (Submodule.span R {g}).zero_mem

end MonomialCoefficients
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
