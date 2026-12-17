import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ReducedSeriesAlgebraicity
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {z : Subalgebra vk.integer K} [IsLocalRing z] {σ : Type}

noncomputable def normalizedReduction (τ : K →ₐ[k] MvPowerSeries σ K) (n : K) : ResidueSeriesFractionField z σ :=
  algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reduceModMaximal z (C n⁻¹ * τ n))

variable (τ : K →ₐ[k] MvPowerSeries σ K)

lemma normalizedReduction_mul {n m : K} (hcn : HasCoeffsIn (z : Set K) (C n⁻¹ * τ n))
    (hcm : HasCoeffsIn (z : Set K) (C m⁻¹ * τ m)) : normalizedReduction (z := z) τ (n * m) = normalizedReduction τ n * normalizedReduction τ m := by
  unfold normalizedReduction
  rw [← map_mul, ← reduceModMaximal_mul hcn hcm, mul_inv, map_mul, map_mul]
  congr 2
  ring

lemma hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit {n : K} (hS : ScalesByUnit (z : Set K) τ n) (hn : n ≠ 0) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * τ n) ∧ HasUnitCoeff z (C n⁻¹ * τ n) := by
  obtain ⟨u, hu, hu1, he⟩ := hS
  have : C n⁻¹ * τ n = u := by
    rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [this]
  refine ⟨hu, 0, ?_⟩
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu1]
  exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

lemma normalizedReduction_ne_zero {n : K} (hS : ScalesByUnit (z : Set K) τ n) (hn : n ≠ 0) : normalizedReduction (z := z) τ n ≠ 0 := by
  unfold normalizedReduction
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (reduceModMaximal_ne_zero_iff (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ hS hn).1).2 (hasCoeffsIn_and_hasUnitCoeff_of_scalesByUnit τ hS hn).2

lemma normalizedReduction_one : normalizedReduction (z := z) τ 1 = 1 := by
  unfold normalizedReduction
  rw [inv_one, map_one, one_mul, map_one, reduceModMaximal_one, map_one]

lemma hasCoeffsIn_C {x : K} (hx : x ∈ z) : HasCoeffsIn (z : Set K) (C x : MvPowerSeries σ K) := by
  have : (C x : MvPowerSeries σ K) = map (subalgebraVal z) (C ⟨x, hx⟩) := by rw [map_C]; rfl
  rw [this]; exact hasCoeffsIn_map_subalgebraVal _

lemma normalizedReduction_of_isUnitIn (hτ : MapsCoeffsInto τ (z : Set K)) {v : K} (hv : IsUnitIn z v) :
    normalizedReduction (z := z) τ v = algebraMap (IsLocalRing.ResidueField z) (ResidueSeriesFractionField z σ) (IsLocalRing.residue z ⟨v⁻¹, hv.2.2⟩) *
      algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (reducedSeriesRingHom τ hτ ⟨v, hv.1⟩) := by
  unfold normalizedReduction
  rw [reduceModMaximal_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1), map_mul, reducedSeriesRingHom_apply]
  congr 1
  rw [show (C v⁻¹ : MvPowerSeries σ K) = C ((⟨v⁻¹, hv.2.2⟩ : z) : K) from rfl, reduceModMaximal_C,
    MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

end

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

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
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.NormalizedReduction
