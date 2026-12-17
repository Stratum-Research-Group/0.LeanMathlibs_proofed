import Desingularization.SemistableReduction.SeriesFamilies.ReductionAlgebraicity
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ResidueReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}

noncomputable def reducedNormalizedSeries (τ : K →ₐ[k] MvPowerSeries σ K) (n : K) : ResidueSeriesFractionField z σ :=
  algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduction z (C n⁻¹ * τ n))

variable (τ : K →ₐ[k] MvPowerSeries σ K)

lemma reducedNormalizedSeries_mul {n m : K} (hcn : HasCoeffsIn (z : Set K) (C n⁻¹ * τ n))
    (hcm : HasCoeffsIn (z : Set K) (C m⁻¹ * τ m)) : reducedNormalizedSeries (z := z) τ (n * m) = reducedNormalizedSeries τ n * reducedNormalizedSeries τ m := by
  unfold reducedNormalizedSeries
  rw [← map_mul, ← reduction_mul hcn hcm, mul_inv, map_mul, map_mul]
  congr 2
  ring

lemma hasCoeffsIn_and_hasUnitCoeff_of_mapsToUnitMultiple {n : K} (hS : MapsToUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * τ n) ∧ HasUnitCoeff z (C n⁻¹ * τ n) := by
  obtain ⟨u, hu, hu1, he⟩ := hS
  have h : C n⁻¹ * τ n = u := by
    rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [h]
  refine ⟨hu, 0, ?_⟩
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu1]
  exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

lemma reducedNormalizedSeries_ne_zero {n : K} (hS : MapsToUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) : reducedNormalizedSeries (z := z) τ n ≠ 0 := by
  unfold reducedNormalizedSeries
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (reduction_ne_zero_iff (hasCoeffsIn_and_hasUnitCoeff_of_mapsToUnitMultiple τ hS hn).1).2 (hasCoeffsIn_and_hasUnitCoeff_of_mapsToUnitMultiple τ hS hn).2

lemma reducedNormalizedSeries_one : reducedNormalizedSeries (z := z) τ 1 = 1 := by
  unfold reducedNormalizedSeries
  rw [inv_one, map_one, one_mul, map_one, reduction_one, map_one]

lemma hasCoeffsIn_C {x : K} (hx : x ∈ z) : HasCoeffsIn (z : Set K) (C x : MvPowerSeries σ K) := by
  have h : (C x : MvPowerSeries σ K) = map (valRingHom z) (C ⟨x, hx⟩) := by rw [map_C]; rfl
  rw [h]; exact hasCoeffsIn_map_valRingHom _

lemma reducedNormalizedSeries_of_isUnit (hτ : PreservesCoeffs τ (z : Set K)) {v : K} (hv : Desingularization.LogRegularModels.IsUnitIn z v) :
    reducedNormalizedSeries (z := z) τ v = algebraMap (IsLocalRing.ResidueField z) (ResidueSeriesFractionField z σ) (IsLocalRing.residue z ⟨v⁻¹, hv.2.2⟩) *
      algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reductionRingHom τ hτ ⟨v, hv.1⟩) := by
  unfold reducedNormalizedSeries
  rw [reduction_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1), map_mul, reductionRingHom_apply]
  congr 1
  rw [show (C v⁻¹ : MvPowerSeries σ K) = C ((⟨v⁻¹, hv.2.2⟩ : z) : K) from rfl, reduction_C,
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
end Desingularization.SemistableReduction.BallFamilies.ResidueReduction
