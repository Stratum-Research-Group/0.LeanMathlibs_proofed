import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.FramedSemistableRingUnits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' Kc : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {σ : Type}

theorem hasCoeffsIn_one (S : Subalgebra vk.integer K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_mul {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem scalesByUnit_mul {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m m' : K} (h : ScalesByUnit (S : Set K) τ m)
    (h' : ScalesByUnit (S : Set K) τ m') : ScalesByUnit (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul hu hu', by simp [hu1, hu1'], ?_⟩
  rw [map_mul, hτ, hτ', map_mul]
  ring

theorem scalesByUnit_inv (hA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0)
    (h : ScalesByUnit (S : Set K) τ m) : ScalesByUnit (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : IsUnitIn S (constantCoeff u) := by
    rw [hu1]
    exact ⟨S.one_mem, one_ne_zero, by simpa using S.one_mem⟩
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv (R := S) hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    rw [hτ] at h1
    have hone : (C m * u) * (C m⁻¹ * u⁻¹) = 1 := by
      calc (C m * u) * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) := by rw [map_mul]; ring
        _ = 1 := by rw [mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * ((C m * u) * (C m⁻¹ * u⁻¹)) := by rw [hone, mul_one]
      _ = (τ m⁻¹ * (C m * u)) * (C m⁻¹ * u⁻¹) := by ring
      _ = C m⁻¹ * u⁻¹ := by rw [h1, one_mul]

theorem scalesByUnit_zpow (hA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0)
    (h : ScalesByUnit (S : Set K) τ m) (n : ℤ) : ScalesByUnit (S : Set K) τ (m ^ n) := by
  have hn : ∀ n : ℕ, ScalesByUnit (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => exact ⟨1, hasCoeffsIn_one S, by simp, by simp⟩
    | succ n ih =>
      rw [pow_succ]
      exact scalesByUnit_mul ih h
  rcases n with n | n
  · simpa using hn n
  · rw [zpow_negSucc]
    exact scalesByUnit_inv hA (pow_ne_zero _ hm) (hn _)

theorem scalesByUnit_prod (hA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, ScalesByUnit (S : Set K) τ (f i)) : ScalesByUnit (S : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, hasCoeffsIn_one S, by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact scalesByUnit_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem scalesByUnit_of_eq_C {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (h : τ m = C m) : ScalesByUnit (S : Set K) τ m :=
  ⟨1, hasCoeffsIn_one S, by simp, by rw [h, mul_one]⟩

theorem scalesByUnit_of_eq_C_mul_one_add_X (S : Subalgebra vk.integer K) {τ : PowerSeriesHom vk K Unit} {m : K} (h : τ m = C m * (1 + X ())) :
    ScalesByUnit (S : Set K) τ m := by
  classical
  refine ⟨1 + X (), fun d => ?_, by simp, h⟩
  rw [map_add, coeff_one, coeff_X]
  split_ifs <;> simp [S.one_mem, S.zero_mem, add_mem]

theorem scalesByUnit_of_scalesByUnit_bot {S : Subalgebra vk.integer K} {τ : K → MvPowerSeries σ K} {m : K}
    (h : ScalesByUnit ((⊥ : Subalgebra vk.integer K) : Set K) τ m) : ScalesByUnit (S : Set K) τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => (bot_le : (⊥ : Subalgebra vk.integer K) ≤ S) (hu d), hu1, hτ⟩
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoordinateTranslationDataExists
