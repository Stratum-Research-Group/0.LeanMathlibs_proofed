import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PowerSeriesOnUnitBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

noncomputable def axisSubalgebra (A : FormalFlow L) : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) L :=
  A.Sg.comap (L.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))

variable (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (hS : (A.Sg : Set Ω) ⊆ C.R)

noncomputable def axisCoeff (f : axisSubalgebra A) (e : ℕ) : chartSubring C := ⟨PowerSeries.coeff e (A.τ f), hS (A.Sg_co f e f.2)⟩

theorem coe_axisCoeff (f : axisSubalgebra A) (e : ℕ) : ((axisCoeff A C hS f e : chartSubring C) : L) = PowerSeries.coeff e (A.τ f) := rfl

theorem axisCoeff_add (f g : axisSubalgebra A) (e : ℕ) : axisCoeff A C hS (f + g) e = axisCoeff A C hS f e + axisCoeff A C hS g e := by
  apply Subtype.ext
  simp [coe_axisCoeff]

open Finset in
theorem axisCoeff_mul (f g : axisSubalgebra A) (e : ℕ) :
    axisCoeff A C hS (f * g) e = ∑ p ∈ antidiagonal e, axisCoeff A C hS f p.1 * axisCoeff A C hS g p.2 := by
  apply Subtype.ext
  simp [coe_axisCoeff, PowerSeries.coeff_mul]

theorem axisCoeff_zero (e : ℕ) : axisCoeff A C hS 0 e = 0 := by
  apply Subtype.ext
  simp [coe_axisCoeff]

theorem axisCoeff_one (e : ℕ) : axisCoeff A C hS 1 e = if e = 0 then 1 else 0 := by
  apply Subtype.ext
  by_cases he : e = 0 <;> simp [coe_axisCoeff, PowerSeries.coeff_one, he]

theorem coe_algebraMap_axisSubalgebra (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) :
    ((algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (axisSubalgebra A) c : axisSubalgebra A) : L) = algebraMap k L (c : k) := rfl

theorem axisCoeff_algebraMap_of_ne_zero (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (e : ℕ) (he : e ≠ 0) :
    axisCoeff A C hS (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (axisSubalgebra A) c) e = 0 := by
  apply Subtype.ext
  rw [coe_axisCoeff, coe_algebraMap_axisSubalgebra, A.τ.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, if_neg he]
  rfl

theorem coe_axisCoeff_zero_eq_self (f : axisSubalgebra A) : ((axisCoeff A C hS f 0 : chartSubring C) : L) = f := by
  rw [coe_axisCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

variable (π₂ : chartSubring C →+* Ω) (ζ : Ω)

noncomputable def seriesValue (f : axisSubalgebra A) : Ω := ∑' e, π₂ (axisCoeff A C hS f e) * ζ ^ e

variable {π₂ ζ} (hπ : ∀ x, ‖π₂ x‖ ≤ 1) (hζ : ‖ζ‖ < 1)
include hπ hζ

noncomputable def axisSeriesRingHom [CompleteSpace Ω] : axisSubalgebra A →+* Ω where
  toFun := seriesValue A C hS π₂ ζ
  map_one' := by
    unfold seriesValue
    rw [tsum_eq_single 0 (fun _ he => by rw [axisCoeff_one, if_neg he, map_zero, zero_mul])]
    simp [axisCoeff_one]
  map_zero' := by
    unfold seriesValue
    simp [axisCoeff_zero]
  map_add' f g := by
    unfold seriesValue
    simp only [axisCoeff_add, RingHom.map_add]
    exact tsum_add_mul_pow
      (a := fun e => π₂ (axisCoeff A C hS f e)) (b := fun e => π₂ (axisCoeff A C hS g e))
      (fun e => hπ _) (fun e => hπ _) hζ
  map_mul' f g := by
    unfold seriesValue
    simp only [axisCoeff_mul, RingHom.map_finsetSum, map_mul]
    exact tsum_sum_antidiagonal_mul_pow_eq_mul
      (a := fun e => π₂ (axisCoeff A C hS f e)) (b := fun e => π₂ (axisCoeff A C hS g e))
      (fun e => hπ _) (fun e => hπ _) hζ

theorem axisSeriesRingHom_apply [CompleteSpace Ω] (f : axisSubalgebra A) : axisSeriesRingHom A C hS hπ hζ f = ∑' e, π₂ (axisCoeff A C hS f e) * ζ ^ e := rfl

theorem axisSeriesRingHom_algebraMap [CompleteSpace Ω] (c : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (x : chartSubring C) (hx : (x : L) = algebraMap k L (c : k)) :
    axisSeriesRingHom A C hS hπ hζ (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (axisSubalgebra A) c) = π₂ x := by
  rw [axisSeriesRingHom_apply, tsum_eq_single 0 (fun e he => by rw [axisCoeff_algebraMap_of_ne_zero A C hS c e he, map_zero, zero_mul])]
  rw [pow_zero, mul_one]
  congr 1
  apply Subtype.ext
  rw [coe_axisCoeff_zero_eq_self, hx, coe_algebraMap_axisSubalgebra]

theorem norm_axisSeriesRingHom_le_one [CompleteSpace Ω] (f : axisSubalgebra A) : ‖axisSeriesRingHom A C hS hπ hζ f‖ ≤ 1 :=
  norm_tsum_mul_pow_le_one (fun _ => hπ _) hζ

theorem norm_axisSeriesRingHom_sub_lt_one [CompleteSpace Ω] (f : axisSubalgebra A) (x : chartSubring C) (hx : (x : L) = f) :
    ‖axisSeriesRingHom A C hS hπ hζ f - π₂ x‖ < 1 := by
  have h := norm_tsum_mul_pow_sub_coeff_zero_lt_one (a := fun e => π₂ (axisCoeff A C hS f e)) (fun e => hπ _) hζ
  have e0 : axisCoeff A C hS f 0 = x := Subtype.ext (by rw [coe_axisCoeff_zero_eq_self, hx])
  rw [e0] at h
  exact h

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.RatioSeriesCoefficients
