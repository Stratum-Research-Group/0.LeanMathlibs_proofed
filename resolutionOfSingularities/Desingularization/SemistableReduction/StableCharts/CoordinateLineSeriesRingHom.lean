import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.StableCharts.PowerSeriesUnitBall
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def axisRing (A : FormalFlow L) : Subalgebra k L := A.Sg.comap L.val

variable (A : FormalFlow L) (C : MonomialChart (normValuation Ω) L) (hS : (A.Sg : Set Ω) ⊆ C.R)

noncomputable def axisCoeffChart (f : axisRing A) (e : ℕ) : chartSubring C := ⟨PowerSeries.coeff e (A.τ f), hS (A.Sg_co f e f.2)⟩

theorem coe_axisCoeffChart (f : axisRing A) (e : ℕ) : ((axisCoeffChart A C hS f e : chartSubring C) : L) = PowerSeries.coeff e (A.τ f) := rfl

theorem axisCoeffChart_add (f g : axisRing A) (e : ℕ) : axisCoeffChart A C hS (f + g) e = axisCoeffChart A C hS f e + axisCoeffChart A C hS g e := by
  apply Subtype.ext
  simp [coe_axisCoeffChart]

open Finset in
theorem axisCoeffChart_mul (f g : axisRing A) (e : ℕ) :
    axisCoeffChart A C hS (f * g) e = ∑ p ∈ antidiagonal e, axisCoeffChart A C hS f p.1 * axisCoeffChart A C hS g p.2 := by
  apply Subtype.ext
  simp [coe_axisCoeffChart, PowerSeries.coeff_mul]

theorem axisCoeffChart_zero (e : ℕ) : axisCoeffChart A C hS 0 e = 0 := by
  apply Subtype.ext
  simp [coe_axisCoeffChart]

theorem axisCoeffChart_one (e : ℕ) : axisCoeffChart A C hS 1 e = if e = 0 then 1 else 0 := by
  apply Subtype.ext
  by_cases he : e = 0 <;> simp [coe_axisCoeffChart, PowerSeries.coeff_one, he]

theorem axisCoeffChart_algebraMap_of_ne_zero (c : k) (e : ℕ) (he : e ≠ 0) : axisCoeffChart A C hS (algebraMap k (axisRing A) c) e = 0 := by
  apply Subtype.ext
  simp [coe_axisCoeffChart, Algebra.algebraMap_eq_smul_one, PowerSeries.coeff_one, he]

theorem coe_axisCoeffChart_apply_zero (f : axisRing A) : ((axisCoeffChart A C hS f 0 : chartSubring C) : L) = f := by
  rw [coe_axisCoeffChart, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

variable (π₂ : chartSubring C →+* Ω) (ζ : Ω)

noncomputable def axisSeriesEval (f : axisRing A) : Ω := ∑' e, π₂ (axisCoeffChart A C hS f e) * ζ ^ e

variable {π₂ ζ} (hπ : ∀ x, ‖π₂ x‖ ≤ 1) (hζ : ‖ζ‖ < 1)
include hπ hζ

set_option maxHeartbeats 850000 in
noncomputable def axisSeriesRingHom [CompleteSpace Ω] : axisRing A →+* Ω where
  toFun := axisSeriesEval A C hS π₂ ζ
  map_one' := by
    unfold axisSeriesEval
    rw [tsum_eq_single 0 (fun _ he => by rw [axisCoeffChart_one, if_neg he, map_zero, zero_mul])]
    simp [axisCoeffChart_one]
  map_zero' := by
    unfold axisSeriesEval
    simp [axisCoeffChart_zero]
  map_add' f g := by
    unfold axisSeriesEval
    simp only [axisCoeffChart_add, RingHom.map_add]
    exact tsum_add_mul_pow_eq_add
      (a := fun e => π₂ (axisCoeffChart A C hS f e)) (b := fun e => π₂ (axisCoeffChart A C hS g e))
      (fun e => hπ _) (fun e => hπ _) hζ
  map_mul' f g := by
    unfold axisSeriesEval
    simp only [axisCoeffChart_mul, RingHom.map_finsetSum, map_mul]
    exact tsum_antidiagonal_mul_pow_eq_mul
      (a := fun e => π₂ (axisCoeffChart A C hS f e)) (b := fun e => π₂ (axisCoeffChart A C hS g e))
      (fun e => hπ _) (fun e => hπ _) hζ

theorem axisSeriesRingHom_apply [CompleteSpace Ω] (f : axisRing A) : axisSeriesRingHom A C hS hπ hζ f = ∑' e, π₂ (axisCoeffChart A C hS f e) * ζ ^ e := rfl

theorem axisSeriesRingHom_algebraMap [CompleteSpace Ω] (c : k) (x : chartSubring C) (hx : (x : L) = algebraMap k L c) :
    axisSeriesRingHom A C hS hπ hζ (algebraMap k (axisRing A) c) = π₂ x := by
  rw [axisSeriesRingHom_apply, tsum_eq_single 0 (fun e he => by rw [axisCoeffChart_algebraMap_of_ne_zero A C hS c e he, map_zero, zero_mul])]
  rw [pow_zero, mul_one]
  congr 1
  apply Subtype.ext
  rw [coe_axisCoeffChart_apply_zero, hx]; rfl

theorem norm_axisSeriesRingHom_le_one [CompleteSpace Ω] (f : axisRing A) : ‖axisSeriesRingHom A C hS hπ hζ f‖ ≤ 1 :=
  norm_tsum_mul_pow_le_one (fun _ => hπ _) hζ

theorem norm_axisSeriesRingHom_sub_lt_one [CompleteSpace Ω] (f : axisRing A) (x : chartSubring C) (hx : (x : L) = f) :
    ‖axisSeriesRingHom A C hS hπ hζ f - π₂ x‖ < 1 := by
  have h := norm_tsum_mul_pow_sub_const_lt_one (a := fun e => π₂ (axisCoeffChart A C hS f e)) (fun e => hπ _) hζ
  have e0 : axisCoeffChart A C hS f 0 = x := Subtype.ext (by rw [coe_axisCoeffChart_apply_zero, hx])
  rw [e0] at h
  exact h

end Desingularization.SemistableReduction.FormalFlows.CoefficientChartSeries
