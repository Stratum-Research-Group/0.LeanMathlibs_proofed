import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.BoundaryIdealGenerator
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.LogBlowupCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem coefIn_mul {S : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem fun e _ => mul_mem (hF _) (hG _)

theorem scalesByUnit_one {S : Subalgebra vk.integer K} (τ : PowerSeriesHom vk K σ) : ScalesByUnit (S : Set K) τ 1 :=
  ⟨1, fun d => by classical rw [coeff_one]; split_ifs <;> simp [one_mem S, zero_mem S], by simp, by simp⟩

theorem scalesByUnit_mul {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m m' : K} (h : ScalesByUnit (S : Set K) τ m)
    (h' : ScalesByUnit (S : Set K) τ m') : ScalesByUnit (S : Set K) τ (m * m') := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  obtain ⟨u', hu', hu1', hτ'⟩ := h'
  refine ⟨u * u', coefIn_mul hu hu', by rw [map_mul, hu1, hu1', mul_one], ?_⟩
  rw [map_mul, hτ, hτ', map_mul]
  ring

theorem scalesByUnit_inv (hSA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0)
    (h : ScalesByUnit (S : Set K) τ m) : ScalesByUnit (S : Set K) τ m⁻¹ := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  have hU : IsUnitIn S (constantCoeff u) := by
    rw [hu1]; exact ⟨one_mem S, one_ne_zero, by rw [inv_one]; exact one_mem S⟩
  obtain ⟨hinv, hmul⟩ := hSA.coefIn_inv hu hU
  refine ⟨u⁻¹, hinv, ?_, ?_⟩
  · rw [MvPowerSeries.constantCoeff_inv, hu1, inv_one]
  · have h1 : τ m⁻¹ * τ m = 1 := by rw [← map_mul, inv_mul_cancel₀ hm, map_one]
    have h2 : τ m * (C m⁻¹ * u⁻¹) = 1 := by
      rw [hτ, show C m * u * (C m⁻¹ * u⁻¹) = C (m * m⁻¹) * (u * u⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm, hmul, map_one, one_mul]
    calc τ m⁻¹ = τ m⁻¹ * (τ m * (C m⁻¹ * u⁻¹)) := by rw [h2, mul_one]
      _ = C m⁻¹ * u⁻¹ := by rw [← mul_assoc, h1, one_mul]

theorem scalesByUnit_zpow (hSA : CoeffSpanProperties vk) {S : Subalgebra vk.integer K} {τ : PowerSeriesHom vk K σ} {m : K} (hm : m ≠ 0)
    (h : ScalesByUnit (S : Set K) τ m) : ∀ n : ℤ, ScalesByUnit (S : Set K) τ (m ^ n) := by
  have hnat : ∀ n : ℕ, ScalesByUnit (S : Set K) τ (m ^ n) := by
    intro n
    induction n with
    | zero => rw [pow_zero]; exact scalesByUnit_one τ
    | succ n ih => rw [pow_succ]; exact scalesByUnit_mul ih h
  intro n
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hnat n
  | negSucc n => rw [zpow_negSucc]; exact scalesByUnit_inv hSA (pow_ne_zero _ hm) (hnat _)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]
variable {K : Type u} [Field K] [Algebra k K]

theorem mem_radical_of_mem_span {R : Subalgebra vk.integer K} {I : Set K} (hI : span R I ⊆ R) {f : K} (hf : f ∈ span R I) :
    f ∈ radical R I :=
  ⟨hI hf, 1, by rw [pow_one]; exact hf⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall

open scoped BigOperators
open MvPowerSeries

namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

variable {K : Type u} [Field K] [Algebra k K]

theorem one_mem_monomials {π : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hπ : π R ⊆ R) : (1 : K) ∈ monomials π R :=
  ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, by rw [pow_one, mem_span_singleton]; exact ⟨f, hπ hf, by ring⟩⟩⟩

theorem eq_of_isCenterOnModel (hC : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s : IdealSheaf vk K} {w : SeminormPoint vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) {R R' : Subalgebra vk.integer K} (h : IsCenterOnModel F s w R) (h' : IsCenterOnModel F s w R') : R = R' :=
  (hC.cn.ex hs hw).unique h h'

theorem hasLogCoordinates_pullback_of_hasLogCoordinatesAtCenter (hC : LogTaylorCalculus vk) {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s : IdealSheaf vk K} {w : SeminormPoint vk K} (hs : F.IsAdmissibleIdeal F.X s)
    (hw : w ∈ F.tube F.X) (hg : HasLogCoordinatesAtCenter F s w) {R : Subalgebra vk.integer K} (h : IsCenterOnModel F s w R) : HasLogCoordinates (pullback F.X F.π) R := by
  obtain ⟨R', h', hg'⟩ := hg
  rw [eq_of_isCenterOnModel hC hs hw h h']; exact hg'

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBall
