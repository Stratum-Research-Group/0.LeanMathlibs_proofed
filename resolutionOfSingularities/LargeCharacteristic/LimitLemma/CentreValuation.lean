import LargeCharacteristic.CentreFacts
import LargeCharacteristic.RealValuation

noncomputable section

namespace LargeCharacteristic

open scoped ENNReal NNReal

def centreValuation_toWithTop (x : ℝ≥0∞) : WithTop ℝ :=
  WithTop.map (fun y : ℝ≥0 => (y : ℝ)) x

theorem centreValuation_toWithTop_top : centreValuation_toWithTop ⊤ = ⊤ := rfl

theorem centreValuation_toWithTop_zero : centreValuation_toWithTop 0 = 0 := by
  simp [centreValuation_toWithTop]
  rfl

theorem centreValuation_toWithTop_coe (x : ℝ≥0) :
    centreValuation_toWithTop (x : ℝ≥0∞) = ((x : ℝ) : WithTop ℝ) := rfl

theorem centreValuation_toWithTop_add (x y : ℝ≥0∞) :
    centreValuation_toWithTop (x + y) =
      centreValuation_toWithTop x + centreValuation_toWithTop y := by
  induction x using ENNReal.recTopCoe with
  | top => simp [centreValuation_toWithTop_top]
  | coe x =>
    induction y using ENNReal.recTopCoe with
    | top => simp [centreValuation_toWithTop_top]
    | coe y =>
      rw [← ENNReal.coe_add, centreValuation_toWithTop_coe, centreValuation_toWithTop_coe,
        centreValuation_toWithTop_coe, NNReal.coe_add, WithTop.coe_add]

theorem centreValuation_toWithTop_monotone : Monotone centreValuation_toWithTop := by
  intro x y h
  induction y using ENNReal.recTopCoe with
  | top => exact le_top
  | coe y =>
    induction x using ENNReal.recTopCoe with
    | top => exact absurd h (by simp)
    | coe x =>
      rw [centreValuation_toWithTop_coe, centreValuation_toWithTop_coe, WithTop.coe_le_coe]
      exact_mod_cast ENNReal.coe_le_coe.1 h

instance centreValuation_isDomain {σ k : Type*} [Field k] : IsDomain (MvPowerSeries σ k) :=
  NoZeroDivisors.to_isDomain _

variable {σ k : Type*} [Fintype σ] [Field k]

def centreValuation (C : Centre σ k) : RealValuation (MvPowerSeries σ k) :=
  AddValuation.of (fun g => centreValuation_toWithTop (C.value g))
    (by simp [centreValuation_toWithTop_top])
    (by simp [centreValuation_toWithTop_zero])
    (fun g h => by
      rw [← centreValuation_toWithTop_monotone.map_min]
      exact centreValuation_toWithTop_monotone (C.min_value_le_value_add g h))
    (fun g h => by simp only [C.value_mul, centreValuation_toWithTop_add])

theorem centreValuation_apply (C : Centre σ k) (g : MvPowerSeries σ k) :
    centreValuation C g = centreValuation_toWithTop (C.value g) := rfl

end LargeCharacteristic
