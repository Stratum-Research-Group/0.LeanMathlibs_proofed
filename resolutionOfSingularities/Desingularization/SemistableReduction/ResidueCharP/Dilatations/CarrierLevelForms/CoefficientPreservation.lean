import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra vk.integer K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (R : Set K) G) :
    HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun x _ => R.mul_mem (hF _) (hG _)

theorem mapsCoeffsInto_of_isLocalizationOf (hA : CoeffSpanProperties vk) (τ : PowerSeriesHom vk K σ) {A R : Subalgebra vk.integer K} (hτ : IsDeformationMap τ)
    (hk : ∀ f ∈ A, HasCoeffsIn (R : Set K) (τ f)) (hl : IsLocalizationOf A R) : MapsCoeffsInto τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv (hk b hb) hc
  have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    calc τ b⁻¹ = (τ b * (τ b)⁻¹) * τ b⁻¹ := by rw [hmul, one_mul]
      _ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [mul_comm (τ b), mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul (hk a ha) hinv

theorem mapsCoeffsInto_submodule_mul (τ : PowerSeriesHom vk K σ) {R : Subalgebra vk.integer K} {M N : Submodule R K} (hM : MapsCoeffsInto τ (M : Set K)) (hN : MapsCoeffsInto τ (N : Set K)) :
    MapsCoeffsInto τ ((M * N : Submodule R K) : Set K) := by
  classical
  intro f hf
  induction hf using Submodule.mul_induction_on' with
  | mem_mul_mem m hm n hn =>
    intro d
    rw [map_mul, coeff_mul]
    exact Submodule.sum_mem _ fun x _ => Submodule.mul_mem_mul (hM m hm _) (hN n hn _)
  | add x _ y _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx d) (hy d)

end Desingularization.SemistableReduction.LevelIdeals
