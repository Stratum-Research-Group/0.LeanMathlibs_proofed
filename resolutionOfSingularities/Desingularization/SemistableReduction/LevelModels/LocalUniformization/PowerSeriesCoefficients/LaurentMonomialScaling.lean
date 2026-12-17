import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.ComposeExpansions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem laurentMonomial_eq_prod {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ i, (e i : K) ^ a i := by
  simp [LogCharts.laurentMonomial]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem laurentMonomial_single {r : ℕ} (e : Fin r → Kˣ) (i : Fin r) : LogCharts.laurentMonomial e (Pi.single i 1) = e i := by
  rw [laurentMonomial_eq_prod, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.mem_univ i) h

section
variable {σ : Type}

theorem scalesByUnit_one {S : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) : ScalesByUnit (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem S, zero_mem S], by simp, by simp⟩

theorem scalesByUnit_mul {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m m' : K} (h : ScalesByUnit (S : Set K) τ m)
    (h' : ScalesByUnit (S : Set K) τ m') : ScalesByUnit (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', ?_, by rw [map_mul, hu1, hu1', mul_one], ?_⟩
  · rw [FlattenComposeExpansions.hasCoeffsIn_iff_mem_range_map]
    exact Subring.mul_mem _ ((FlattenComposeExpansions.hasCoeffsIn_iff_mem_range_map S _).1 hu) ((FlattenComposeExpansions.hasCoeffsIn_iff_mem_range_map S _).1 hu')
  · rw [map_mul, hτ, hτ', map_mul]
    ring

theorem scalesByUnit_inv {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0) (h : ScalesByUnit (S : Set K) τ m) :
    ScalesByUnit (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : IsUnitIn S (constantCoeff u) := by
    rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
  obtain ⟨hinv, hmul⟩ := FlattenComposeExpansions.hasCoeffsIn_inv_and_mul_inv_eq_one hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    have h2 : τ m * (C m⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C m * u * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * (τ m * (C m⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C m⁻¹ * u⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem scalesByUnit_zpow {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0) (h : ScalesByUnit (S : Set K) τ m) :
    ∀ n : ℤ, ScalesByUnit (S : Set K) τ (m ^ n) := by
  have hnat : ∀ n : ℕ, ScalesByUnit (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact scalesByUnit_one τ
    | succ n ih => rw [pow_succ]; exact scalesByUnit_mul ih h
  intro n
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n => rw [zpow_negSucc]; exact scalesByUnit_inv (pow_ne_zero _ hm) (hnat _)

theorem scalesByUnit_laurentMonomial {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {r : ℕ} (e : Fin r → Kˣ)
    (he : ∀ i, ScalesByUnit (S : Set K) τ (e i)) (a : Fin r → ℤ) : ScalesByUnit (S : Set K) τ (LogCharts.laurentMonomial e a) := by
  rw [laurentMonomial_eq_prod]
  exact Finset.prod_induction _ (fun m => ScalesByUnit (S : Set K) τ m) (fun _ _ h h' => scalesByUnit_mul h h')
    (scalesByUnit_one τ) (fun i _ => scalesByUnit_zpow (Units.ne_zero _) (he i) _)

theorem scalesByUnit_of_isUnitIn {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} (hτ : IsDeformationMap τ) (hk : MapsCoeffsInto τ (S : Set K)) {u : K}
    (hu : IsUnitIn S u) : ScalesByUnit (S : Set K) τ u := by
  refine ⟨C u⁻¹ * τ u, fun d => ?_, ?_, ?_⟩
  · rw [coeff_C_mul]
    exact Subalgebra.mul_mem _ hu.2.2 (hk u hu.1 d)
  · rw [map_mul, constantCoeff_C, hτ u, inv_mul_cancel₀ hu.2.1]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hu.2.1, map_one, one_mul]

theorem scalesByUnit_of_eq_C_mul_one_add_X {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {f : K} (j : σ) (h : τ f = C f * (1 + C 1 * X j)) :
    ScalesByUnit (S : Set K) τ f := by
  refine ⟨1 + C 1 * X j, fun d => ?_, ?_, h⟩
  · classical
    rw [map_one, one_mul, map_add, coeff_one, coeff_X]
    split_ifs <;> simp [one_mem S, zero_mem S, add_mem (one_mem S) (one_mem S)]
  · simp

end

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.LogCoordinateSystems
