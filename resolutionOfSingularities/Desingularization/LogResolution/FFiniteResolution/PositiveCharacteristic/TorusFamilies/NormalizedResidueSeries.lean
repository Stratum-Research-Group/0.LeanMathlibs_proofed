import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueTranscendenceBasisLift
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}

noncomputable def normalizedResidueSeries (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (n : K) : ResidueSeriesFractionField z σ :=
  algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C n⁻¹ * τ n))

variable (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)

lemma normalizedResidueSeries_mul {n m : K} (hcn : HasCoeffsIn (z : Set K) (C n⁻¹ * τ n))
    (hcm : HasCoeffsIn (z : Set K) (C m⁻¹ * τ m)) : normalizedResidueSeries (z := z) τ (n * m) = normalizedResidueSeries τ n * normalizedResidueSeries τ m := by
  unfold normalizedResidueSeries
  rw [← map_mul, ← residueSeries_mul hcn hcm, mul_inv, map_mul, map_mul]
  congr 2
  ring

lemma hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple {n : K} (hS : IsUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * τ n) ∧ HasUnitCoeff z (C n⁻¹ * τ n) := by
  obtain ⟨u, hu, hu1, he⟩ := hS
  have : C n⁻¹ * τ n = u := by
    rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [this]
  refine ⟨hu, 0, ?_⟩
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu1]
  exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

lemma normalizedResidueSeries_ne_zero {n : K} (hS : IsUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) : normalizedResidueSeries (z := z) τ n ≠ 0 := by
  unfold normalizedResidueSeries
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (residueSeries_ne_zero_iff (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ hS hn).1).2 (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ hS hn).2

lemma normalizedResidueSeries_one : normalizedResidueSeries (z := z) τ 1 = 1 := by
  unfold normalizedResidueSeries
  rw [inv_one, map_one, one_mul, map_one, residueSeries_one, map_one]

lemma hasCoeffsIn_C {x : K} (hx : x ∈ z) : HasCoeffsIn (z : Set K) (C x : MvPowerSeries σ K) := by
  have : (C x : MvPowerSeries σ K) = map (valRingHom z) (C ⟨x, hx⟩) := by rw [map_C]; rfl
  rw [this]; exact hasCoeffsIn_map_valRingHom _

lemma normalizedResidueSeries_of_isUnitIn (hτ : Preserves τ (z : Set K)) {v : K} (hv : IsUnitIn z v) :
    normalizedResidueSeries (z := z) τ v = algebraMap (IsLocalRing.ResidueField z) (ResidueSeriesFractionField z σ) (IsLocalRing.residue z ⟨v⁻¹, hv.2.2⟩) *
      algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ ⟨v, hv.1⟩) := by
  unfold normalizedResidueSeries
  rw [residueSeries_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1), map_mul, residueSeriesRingHom_apply]
  congr 1
  rw [show (C v⁻¹ : MvPowerSeries σ K) = C ((⟨v⁻¹, hv.2.2⟩ : z) : K) from rfl, residueSeries_C,
    MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  unfold LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

lemma laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by
  unfold LogCharts.laurentMonomial; simp

lemma laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial; exact Units.ne_zero _

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
