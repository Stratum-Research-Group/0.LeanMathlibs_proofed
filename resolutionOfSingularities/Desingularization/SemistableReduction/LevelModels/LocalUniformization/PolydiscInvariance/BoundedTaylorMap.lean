import Desingularization.MathlibCompat.RingHom
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.TaylorShift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls
universe u

section
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties vk) (η : SeminormPoint vk K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ]
include hWeightedBoundProperties hR

theorem isBoundedOnPolydisc_taylorShift {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) : IsBoundedOnPolydisc η (fun _ => 1) (taylorShift F) t := by
  refine hWeightedBoundProperties.subst (fun _ => zero_le_one) (fun _ => zero_le_one) h (fun i => ⟨by simp [taylorShiftSubst], ?_⟩)
  have hX := (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ ⊕ σ => (1 : ℝ)) (fun _ => zero_le_one)).2
  exact (hWeightedBoundProperties.add (fun _ => zero_le_one) (hX (Sum.inl i)) (hX (Sum.inr i))).1

theorem isBoundedOnPolydisc_coeffInSecond_taylorShift {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) (m : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => 1) (coeffInSecond (taylorShift F) m) t :=
  (isBoundedOnPolydisc_one_iff η hR).2 fun d => by rw [coeff_coeffInSecond]; exact (isBoundedOnPolydisc_one_iff η hR).1 (isBoundedOnPolydisc_taylorShift hWeightedBoundProperties η hR h) _

theorem coeffInSecond_taylorShift_mem_boundedSeries {F : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeffInSecond (taylorShift F) m ∈ boundedSeries hWeightedBoundProperties η hR σ := by
  obtain ⟨t, ht⟩ := hF
  exact ⟨t, isBoundedOnPolydisc_coeffInSecond_taylorShift hWeightedBoundProperties η hR ht m⟩

noncomputable def taylorCoeff (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) : boundedSeries hWeightedBoundProperties η hR σ := ⟨coeffInSecond (taylorShift F.1) m, coeffInSecond_taylorShift_mem_boundedSeries hWeightedBoundProperties η hR F.2 m⟩

theorem taylorCoeff_zero (F : boundedSeries hWeightedBoundProperties η hR σ) : taylorCoeff hWeightedBoundProperties η hR F 0 = F := Subtype.ext (coeffInSecond_taylorShift_zero F.1)

open Classical in
theorem taylorCoeff_one (m : σ →₀ ℕ) : taylorCoeff hWeightedBoundProperties η hR (1 : boundedSeries hWeightedBoundProperties η hR σ) m = if m = 0 then 1 else 0 := by
  apply Subtype.ext
  simp only [taylorCoeff, OneMemClass.coe_one]
  rw [taylorShift_one, show (1 : MvPowerSeries (σ ⊕ σ) K) = C 1 from map_one _ |>.symm, coeffInSecond_C]
  split_ifs <;> simp

theorem taylorCoeff_add (F G : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    taylorCoeff hWeightedBoundProperties η hR (F + G) m = taylorCoeff hWeightedBoundProperties η hR F m + taylorCoeff hWeightedBoundProperties η hR G m := by
  apply Subtype.ext
  simp only [taylorCoeff, Subalgebra.coe_add]
  rw [taylorShift_add, coeffInSecond_add]

open Classical in
theorem taylorCoeff_mul (F G : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    taylorCoeff hWeightedBoundProperties η hR (F * G) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, taylorCoeff hWeightedBoundProperties η hR F p.1 * taylorCoeff hWeightedBoundProperties η hR G p.2 := by
  apply Subtype.ext
  simp only [taylorCoeff, Subalgebra.coe_mul]
  rw [taylorShift_mul, coeffInSecond_mul]
  push_cast
  rfl

variable (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)

noncomputable def boundedToAmbient : boundedSeries hWeightedBoundProperties η hR σ →+* A.Ω := A.ι.toRingHom.comp (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ))

theorem valuation_boundedToAmbient (F : boundedSeries hWeightedBoundProperties η hR σ) : A.w.v (boundedToAmbient hWeightedBoundProperties η hR A F) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K) := by
  simp only [boundedToAmbient, RingHom.coe_comp, Function.comp_apply]
  rw [show A.ι.toRingHom _ = A.ι _ from rfl, A.val, gaussValuationFraction_algebraMap]

theorem boundedToAmbient_injective : Function.Injective (boundedToAmbient hWeightedBoundProperties η hR A) := by
  simp only [boundedToAmbient, RingHom.coe_comp]
  exact (RingHom.injective _).comp (IsFractionRing.injective _ _)

noncomputable def taylorShiftEval (F : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ A.Ω := fun m => boundedToAmbient hWeightedBoundProperties η hR A (taylorCoeff hWeightedBoundProperties η hR F m)

theorem coeff_taylorShiftEval (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeff m (taylorShiftEval hWeightedBoundProperties η hR A F) = boundedToAmbient hWeightedBoundProperties η hR A (taylorCoeff hWeightedBoundProperties η hR F m) := rfl

noncomputable def taylorRingHomBounded : boundedSeries hWeightedBoundProperties η hR σ →+* MvPowerSeries σ A.Ω where
  toFun F := taylorShiftEval hWeightedBoundProperties η hR A F
  map_one' := by
    classical
    ext m
    show coeff m (taylorShiftEval hWeightedBoundProperties η hR A 1) = _
    rw [coeff_taylorShiftEval, taylorCoeff_one, coeff_one]
    split_ifs <;> simp
  map_mul' F G := by
    classical
    ext m
    show coeff m (taylorShiftEval hWeightedBoundProperties η hR A (F * G)) = coeff m (taylorShiftEval hWeightedBoundProperties η hR A F * taylorShiftEval hWeightedBoundProperties η hR A G)
    rw [coeff_taylorShiftEval, taylorCoeff_mul, coeff_mul, RingHom.map_finsetSum]
    simp only [map_mul, coeff_taylorShiftEval]
  map_zero' := by
    ext m
    show coeff m (taylorShiftEval hWeightedBoundProperties η hR A 0) = _
    rw [coeff_taylorShiftEval]
    have : taylorCoeff hWeightedBoundProperties η hR (0 : boundedSeries hWeightedBoundProperties η hR σ) m = 0 := by
      apply Subtype.ext; simp only [taylorCoeff, ZeroMemClass.coe_zero]
      rw [show (0 : MvPowerSeries σ K) = C 0 from (map_zero _).symm, taylorShift_C, map_zero]
      ext d; simp [coeff_coeffInSecond]
    rw [this, map_zero, map_zero]
  map_add' F G := by
    ext m
    show coeff m (taylorShiftEval hWeightedBoundProperties η hR A (F + G)) = coeff m (taylorShiftEval hWeightedBoundProperties η hR A F + taylorShiftEval hWeightedBoundProperties η hR A G)
    rw [coeff_taylorShiftEval, taylorCoeff_add, RingHom.map_add, map_add (coeff (R := A.Ω) m), coeff_taylorShiftEval, coeff_taylorShiftEval]

theorem coeff_taylorRingHomBounded (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeff m (taylorRingHomBounded hWeightedBoundProperties η hR A F) = boundedToAmbient hWeightedBoundProperties η hR A (taylorCoeff hWeightedBoundProperties η hR F m) := rfl

theorem constantCoeff_taylorRingHomBounded (F : boundedSeries hWeightedBoundProperties η hR σ) : constantCoeff (taylorRingHomBounded hWeightedBoundProperties η hR A F) = boundedToAmbient hWeightedBoundProperties η hR A F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorRingHomBounded, taylorCoeff_zero]

theorem isUnit_taylorRingHomBounded (y : nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) : IsUnit (taylorRingHomBounded hWeightedBoundProperties η hR A y) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_taylorRingHomBounded]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.ne_zero y.2 ?_
  exact boundedToAmbient_injective hWeightedBoundProperties η hR A (by rw [h, map_zero])

noncomputable def taylorMap : BoundedFractionField hWeightedBoundProperties η hR σ →+* MvPowerSeries σ A.Ω :=
  IsLocalization.lift (M := nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) (isUnit_taylorRingHomBounded hWeightedBoundProperties η hR A)

theorem taylorMap_algebraMap (F : boundedSeries hWeightedBoundProperties η hR σ) :
    taylorMap hWeightedBoundProperties η hR A (algebraMap _ (BoundedFractionField hWeightedBoundProperties η hR σ) F) = taylorRingHomBounded hWeightedBoundProperties η hR A F :=
  IsLocalization.lift_eq _ _

theorem constantCoeff_taylorMap (x : BoundedFractionField hWeightedBoundProperties η hR σ) : constantCoeff (taylorMap hWeightedBoundProperties η hR A x) = A.ι x := by
  have : (constantCoeff.comp (taylorMap hWeightedBoundProperties η hR A)) = A.ι.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) (by
      ext F
      simp only [RingHom.coe_comp, Function.comp_apply, taylorMap_algebraMap, constantCoeff_taylorRingHomBounded]
      rfl)
  exact congrArg (fun f => f x) this

theorem isBoundedOnPolydisc_taylorRingHomBounded (F : boundedSeries hWeightedBoundProperties η hR σ) :
    IsBoundedOnPolydisc A.w (fun _ => 1) (taylorRingHomBounded hWeightedBoundProperties η hR A F) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm η (F : MvPowerSeries σ K)) := by
  refine (isBoundedOnPolydisc_iff_of_support_eq_top A.w A.top).2 fun m => ?_
  rw [radiusPow_one, mul_one, coeff_taylorRingHomBounded, valuation_boundedToAmbient]
  exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (isBoundedOnPolydisc_coeffInSecond_taylorShift hWeightedBoundProperties η hR (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR F.2) m)

end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.TranslationBallInvariantUnderSmallPolydisc
