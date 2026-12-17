import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.GaussExtensionsAndInvariantCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.TaylorMapCoefficients
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

theorem scalesByUnit_one (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : ScalesByUnit (R : Set K) τ 1 :=
  ⟨1, fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem, by simp, by simp⟩

theorem scalesByUnit_mul (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) {m m' : K} (h : ScalesByUnit (R : Set K) τ m)
    (h' : ScalesByUnit (R : Set K) τ m') : ScalesByUnit (R : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, he⟩ := h
  obtain ⟨u', hu', hu1', he'⟩ := h'
  refine ⟨u * u', hasCoeffsIn_mul R hu hu', by rw [map_mul, hu1, hu1', one_mul], ?_⟩
  rw [map_mul, he, he', map_mul]; ring

theorem scalesByUnit_inv (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) {m : K} (hm : m ≠ 0)
    (h : ScalesByUnit (R : Set K) τ m) : ScalesByUnit (R : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, he⟩ := h
  have hG : u * (τ m⁻¹ * C m) = 1 := by
    calc u * (τ m⁻¹ * C m) = (C m * u) * τ m⁻¹ := by ring
      _ = 1 := by rw [← he, ← map_mul, mul_inv_cancel₀ hm, map_one]
  refine ⟨τ m⁻¹ * C m, hasCoeffsIn_of_mul_eq_one R hu (by rw [hu1, inv_one]; exact R.one_mem) hG, ?_, ?_⟩
  · have := congrArg constantCoeff hG
    rw [map_mul, hu1, one_mul, map_one] at this
    exact this
  · rw [← mul_assoc, mul_comm (C m⁻¹), mul_assoc, ← map_mul, inv_mul_cancel₀ hm, map_one, mul_one]

theorem scalesByUnit_prod (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, ScalesByUnit (R : Set K) τ (f i)) : ScalesByUnit (R : Set K) τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact scalesByUnit_one R τ
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    exact scalesByUnit_mul R τ (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem scalesByUnit_of_le {R R' : Subalgebra vk.integer K} (hR : R ≤ R') {τ : PowerSeriesHom vk K σ} {m : K}
    (h : ScalesByUnit (R : Set K) τ m) : ScalesByUnit (R' : Set K) τ m := by
  obtain ⟨u, hu, hu1, he⟩ := h
  exact ⟨u, hasCoeffsIn_mono hR hu, hu1, he⟩

theorem hasCoeffsIn_inv_of_inv_mem (R : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) (hM : IsDeformationMap τ) {h : K} (h0 : h ≠ 0)
    (hi : h⁻¹ ∈ R) (hc : HasCoeffsIn (R : Set K) (τ h)) : HasCoeffsIn (R : Set K) (τ h⁻¹) := by
  refine hasCoeffsIn_of_mul_eq_one R hc (by rw [hM h]; exact hi) ?_
  rw [← map_mul, mul_inv_cancel₀ h0, map_one]

def coeffPreimage (B : Subalgebra vk.integer K) (τ : PowerSeriesHom vk K σ) : Subalgebra vk.integer K where
  carrier := {f | HasCoeffsIn (B : Set K) (τ f)}
  mul_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a * b)); rw [map_mul]; exact hasCoeffsIn_mul B ha hb
  add_mem' {a b} ha hb := by
    change HasCoeffsIn (B : Set K) (τ (a + b)); rw [map_add]; intro d; rw [map_add]; exact B.add_mem (ha d) (hb d)
  algebraMap_mem' c := by
    change HasCoeffsIn (B : Set K) (τ (algebraMap k K c))
    rw [AlgHom.commutes, MvPowerSeries.algebraMap_apply]
    exact hasCoeffsIn_C B (B.algebraMap_mem c)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ToricScaling
