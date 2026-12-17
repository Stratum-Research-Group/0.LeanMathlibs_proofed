import Desingularization.MathlibCompat.RingHom
import Desingularization.LogResolution.StableChartRefinement.ClosedUnitBallSubring
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartSeriesEvaluation
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

def axisSubalgebra (A : FormalFlow L) : Subalgebra k L := A.Sg.comap L.val

variable (A : FormalFlow L) (C : ValuationChart (normValuation Ω) L) (hS : (A.Sg : Set Ω) ⊆ C.R)

noncomputable def coeffInChartRing (f : axisSubalgebra A) (e : ℕ) : centerSubring C := ⟨PowerSeries.coeff e (A.τ f), hS (A.Sg_co f e f.2)⟩

theorem coe_coeffInChartRing (f : axisSubalgebra A) (e : ℕ) : ((coeffInChartRing A C hS f e : centerSubring C) : L) = PowerSeries.coeff e (A.τ f) := rfl

theorem coeffInChartRing_add (f g : axisSubalgebra A) (e : ℕ) : coeffInChartRing A C hS (f + g) e = coeffInChartRing A C hS f e + coeffInChartRing A C hS g e := by
  apply Subtype.ext
  simp [coe_coeffInChartRing]

open Finset in
theorem coeffInChartRing_mul (f g : axisSubalgebra A) (e : ℕ) :
    coeffInChartRing A C hS (f * g) e = ∑ p ∈ antidiagonal e, coeffInChartRing A C hS f p.1 * coeffInChartRing A C hS g p.2 := by
  apply Subtype.ext
  simp [coe_coeffInChartRing, PowerSeries.coeff_mul]

theorem coeffInChartRing_zero (e : ℕ) : coeffInChartRing A C hS 0 e = 0 := by
  apply Subtype.ext
  simp [coe_coeffInChartRing]

theorem coeffInChartRing_one (e : ℕ) : coeffInChartRing A C hS 1 e = if e = 0 then 1 else 0 := by
  apply Subtype.ext
  by_cases he : e = 0 <;> simp [coe_coeffInChartRing, PowerSeries.coeff_one, he]

theorem coe_coeffInChartRing_zero_eq_self (f : axisSubalgebra A) : ((coeffInChartRing A C hS f 0 : centerSubring C) : L) = f := by
  rw [coe_coeffInChartRing, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

variable (π₂ : centerSubring C →+* Ω) (ζ : Ω)

noncomputable def evalSeries (f : axisSubalgebra A) : Ω := ∑' e, π₂ (coeffInChartRing A C hS f e) * ζ ^ e

variable {π₂ ζ} (hπ : ∀ x, ‖π₂ x‖ ≤ 1) (hζ : ‖ζ‖ < 1)
include hπ hζ

set_option maxHeartbeats 2400000 in
noncomputable def evalSeriesRingHom [CompleteSpace Ω] : axisSubalgebra A →+* Ω where
  toFun := evalSeries A C hS π₂ ζ
  map_one' := by
    unfold evalSeries
    rw [tsum_eq_single 0 (fun _ he => by rw [coeffInChartRing_one, if_neg he, map_zero, zero_mul])]
    simp [coeffInChartRing_one]
  map_zero' := by
    unfold evalSeries
    simp [coeffInChartRing_zero]
  map_add' f g := by
    unfold evalSeries
    simp only [coeffInChartRing_add, π₂.map_add]
    exact tsum_add_mul_pow
      (a := fun e => π₂ (coeffInChartRing A C hS f e)) (b := fun e => π₂ (coeffInChartRing A C hS g e))
      (fun e => hπ (coeffInChartRing A C hS f e)) (fun e => hπ (coeffInChartRing A C hS g e)) hζ
  map_mul' f g := by
    unfold evalSeries
    simp only [coeffInChartRing_mul, π₂.map_finsetSum, π₂.map_mul]
    exact tsum_antidiagonal_mul_pow_eq_mul
      (a := fun e => π₂ (coeffInChartRing A C hS f e)) (b := fun e => π₂ (coeffInChartRing A C hS g e))
      (fun e => hπ (coeffInChartRing A C hS f e)) (fun e => hπ (coeffInChartRing A C hS g e)) hζ

theorem evalSeriesRingHom_apply [CompleteSpace Ω] (f : axisSubalgebra A) : evalSeriesRingHom A C hS hπ hζ f = ∑' e, π₂ (coeffInChartRing A C hS f e) * ζ ^ e := rfl

end Desingularization.LogResolution.PushedBall.ChartSeriesEvaluation
