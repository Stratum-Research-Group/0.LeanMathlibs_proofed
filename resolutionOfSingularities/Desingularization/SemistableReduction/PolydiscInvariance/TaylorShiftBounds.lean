import Desingularization.SemistableReduction.PolydiscInvariance.TaylorShift
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.CubeTranslations
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] (hWeightedBoundProperties : WeightedBoundProperties k) (η : Desingularization.LogRegularModels.SeminormPoint k K) (hR : η.R = ⊤) {σ : Type}
  [Finite σ]
include hWeightedBoundProperties hR

theorem isBoundedOnPolydisc_taylorShift {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) : IsBoundedOnPolydisc η (fun _ => 1) (taylorShift F) t := by
  refine hWeightedBoundProperties.subst (fun _ => zero_le_one) (fun _ => zero_le_one) h (fun i => ⟨by simp [taylorShiftSubst], ?_⟩)
  have hX := (hWeightedBoundProperties.const (w := η) (ρ := fun _ : σ ⊕ σ => (1 : ℝ)) (fun _ => zero_le_one)).2
  exact (hWeightedBoundProperties.add (fun _ => zero_le_one) (hX (Sum.inl i)) (hX (Sum.inr i))).1

theorem isBoundedOnPolydisc_coeffInSecondBlock {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => 1) F t) (m : σ →₀ ℕ) :
    IsBoundedOnPolydisc η (fun _ => 1) (coeffInSecondBlock (taylorShift F) m) t :=
  (isBoundedOnPolydisc_one_iff η hR).2 fun d => by rw [coeff_coeffInSecondBlock]; exact (isBoundedOnPolydisc_one_iff η hR).1 (isBoundedOnPolydisc_taylorShift hWeightedBoundProperties η hR h) _

theorem coeffInSecondBlock_taylorShift_mem_boundedSeries {F : MvPowerSeries σ K} (hF : F ∈ boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeffInSecondBlock (taylorShift F) m ∈ boundedSeries hWeightedBoundProperties η hR σ := by
  obtain ⟨t, ht⟩ := hF
  exact ⟨t, isBoundedOnPolydisc_coeffInSecondBlock hWeightedBoundProperties η hR ht m⟩

noncomputable def taylorCoeffBounded (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) : boundedSeries hWeightedBoundProperties η hR σ := ⟨coeffInSecondBlock (taylorShift F.1) m, coeffInSecondBlock_taylorShift_mem_boundedSeries hWeightedBoundProperties η hR F.2 m⟩

theorem taylorCoeffBounded_zero (F : boundedSeries hWeightedBoundProperties η hR σ) : taylorCoeffBounded hWeightedBoundProperties η hR F 0 = F := Subtype.ext (coeffInSecondBlock_taylorShift_zero F.1)

open Classical in
theorem taylorCoeffBounded_one (m : σ →₀ ℕ) : taylorCoeffBounded hWeightedBoundProperties η hR (1 : boundedSeries hWeightedBoundProperties η hR σ) m = if m = 0 then 1 else 0 := by
  apply Subtype.ext
  simp only [taylorCoeffBounded, OneMemClass.coe_one]
  rw [taylorShift_one, show (1 : MvPowerSeries (σ ⊕ σ) K) = C 1 from map_one _ |>.symm, coeffInSecondBlock_C]
  split_ifs <;> simp

theorem taylorCoeffBounded_add (F G : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    taylorCoeffBounded hWeightedBoundProperties η hR (F + G) m = taylorCoeffBounded hWeightedBoundProperties η hR F m + taylorCoeffBounded hWeightedBoundProperties η hR G m := by
  apply Subtype.ext
  simp only [taylorCoeffBounded, Subalgebra.coe_add]
  rw [taylorShift_add, coeffInSecondBlock_add]

open Classical in
theorem taylorCoeffBounded_mul (F G : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    taylorCoeffBounded hWeightedBoundProperties η hR (F * G) m = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, taylorCoeffBounded hWeightedBoundProperties η hR F p.1 * taylorCoeffBounded hWeightedBoundProperties η hR G p.2 := by
  apply Subtype.ext
  simp only [taylorCoeffBounded, Subalgebra.coe_mul]
  rw [taylorShift_mul, coeffInSecondBlock_mul]
  push_cast
  rfl

variable (A : AlgClosedValuedExtension hWeightedBoundProperties η hR σ)

noncomputable def boundedToExtension : boundedSeries hWeightedBoundProperties η hR σ →+* A.Ω := A.ι.toRingHom.comp (algebraMap (boundedSeries hWeightedBoundProperties η hR σ) (BoundedFractionField hWeightedBoundProperties η hR σ))

theorem valuation_boundedToExtension (F : boundedSeries hWeightedBoundProperties η hR σ) : A.w.v (boundedToExtension hWeightedBoundProperties η hR A F) = Desingularization.SemistableReduction.BallPresentations.gaussNorm η (F : MvPowerSeries σ K) := by
  simp only [boundedToExtension, RingHom.coe_comp, Function.comp_apply]
  rw [show A.ι.toRingHom _ = A.ι _ from rfl, A.val, gaussValuationFraction_algebraMap]

theorem boundedToExtension_injective : Function.Injective (boundedToExtension hWeightedBoundProperties η hR A) := by
  simp only [boundedToExtension, RingHom.coe_comp]
  exact (RingHom.injective _).comp (IsFractionRing.injective _ _)

noncomputable def taylorShiftSeries (F : boundedSeries hWeightedBoundProperties η hR σ) : MvPowerSeries σ A.Ω := fun m => boundedToExtension hWeightedBoundProperties η hR A (taylorCoeffBounded hWeightedBoundProperties η hR F m)

theorem coeff_taylorShiftSeries (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeff m (taylorShiftSeries hWeightedBoundProperties η hR A F) = boundedToExtension hWeightedBoundProperties η hR A (taylorCoeffBounded hWeightedBoundProperties η hR F m) := rfl

noncomputable def taylorShiftRingHom : boundedSeries hWeightedBoundProperties η hR σ →+* MvPowerSeries σ A.Ω where
  toFun F := taylorShiftSeries hWeightedBoundProperties η hR A F
  map_one' := by
    classical
    ext m
    show coeff m (taylorShiftSeries hWeightedBoundProperties η hR A 1) = _
    rw [coeff_taylorShiftSeries, taylorCoeffBounded_one, coeff_one]
    split_ifs <;> simp
  map_mul' F G := by
    classical
    ext m
    show coeff m (taylorShiftSeries hWeightedBoundProperties η hR A (F * G)) = coeff m (taylorShiftSeries hWeightedBoundProperties η hR A F * taylorShiftSeries hWeightedBoundProperties η hR A G)
    rw [coeff_taylorShiftSeries, taylorCoeffBounded_mul, coeff_mul, map_sum]
    simp only [map_mul, coeff_taylorShiftSeries]
  map_zero' := by
    ext m
    show coeff m (taylorShiftSeries hWeightedBoundProperties η hR A 0) = _
    rw [coeff_taylorShiftSeries]
    have : taylorCoeffBounded hWeightedBoundProperties η hR (0 : boundedSeries hWeightedBoundProperties η hR σ) m = 0 := by
      apply Subtype.ext; simp only [taylorCoeffBounded, ZeroMemClass.coe_zero]
      rw [show (0 : MvPowerSeries σ K) = C 0 from (map_zero _).symm, taylorShift_C, map_zero]
      ext d; simp [coeff_coeffInSecondBlock]
    rw [this, map_zero, map_zero]
  map_add' F G := by
    ext m
    show coeff m (taylorShiftSeries hWeightedBoundProperties η hR A (F + G)) = coeff m (taylorShiftSeries hWeightedBoundProperties η hR A F + taylorShiftSeries hWeightedBoundProperties η hR A G)
    rw [coeff_taylorShiftSeries, taylorCoeffBounded_add, map_add, map_add, coeff_taylorShiftSeries, coeff_taylorShiftSeries]

theorem coeff_taylorShiftRingHom (F : boundedSeries hWeightedBoundProperties η hR σ) (m : σ →₀ ℕ) :
    coeff m (taylorShiftRingHom hWeightedBoundProperties η hR A F) = boundedToExtension hWeightedBoundProperties η hR A (taylorCoeffBounded hWeightedBoundProperties η hR F m) := rfl

theorem constantCoeff_taylorShiftRingHom (F : boundedSeries hWeightedBoundProperties η hR σ) : constantCoeff (taylorShiftRingHom hWeightedBoundProperties η hR A F) = boundedToExtension hWeightedBoundProperties η hR A F := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_taylorShiftRingHom, taylorCoeffBounded_zero]

theorem isUnit_taylorShiftRingHom (y : nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) : IsUnit (taylorShiftRingHom hWeightedBoundProperties η hR A y) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_taylorShiftRingHom]
  refine isUnit_iff_ne_zero.2 fun h => nonZeroDivisors.ne_zero y.2 ?_
  exact boundedToExtension_injective hWeightedBoundProperties η hR A (by rw [h, map_zero])

noncomputable def taylorMap : BoundedFractionField hWeightedBoundProperties η hR σ →+* MvPowerSeries σ A.Ω :=
  IsLocalization.lift (M := nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) (isUnit_taylorShiftRingHom hWeightedBoundProperties η hR A)

theorem taylorMap_algebraMap (F : boundedSeries hWeightedBoundProperties η hR σ) :
    taylorMap hWeightedBoundProperties η hR A (algebraMap _ (BoundedFractionField hWeightedBoundProperties η hR σ) F) = taylorShiftRingHom hWeightedBoundProperties η hR A F :=
  IsLocalization.lift_eq _ _

theorem constantCoeff_taylorMap (x : BoundedFractionField hWeightedBoundProperties η hR σ) : constantCoeff (taylorMap hWeightedBoundProperties η hR A x) = A.ι x := by
  have : (constantCoeff.comp (taylorMap hWeightedBoundProperties η hR A)) = A.ι.toRingHom :=
    IsLocalization.ringHom_ext (nonZeroDivisors (boundedSeries hWeightedBoundProperties η hR σ)) (by
      ext F
      simp only [RingHom.coe_comp, Function.comp_apply, taylorMap_algebraMap, constantCoeff_taylorShiftRingHom]
      rfl)
  exact congrArg (fun f => f x) this

theorem isBoundedOnPolydisc_taylorShiftRingHom (F : boundedSeries hWeightedBoundProperties η hR σ) :
    IsBoundedOnPolydisc A.w (fun _ => 1) (taylorShiftRingHom hWeightedBoundProperties η hR A F) (Desingularization.SemistableReduction.BallPresentations.gaussNorm η (F : MvPowerSeries σ K)) := by
  refine (isBoundedOnPolydisc_iff_of_ring_eq_top A.w A.top).2 fun m => ?_
  rw [radiusPow_one, mul_one, coeff_taylorShiftRingHom, valuation_boundedToExtension]
  exact gaussNorm_le_of_isBoundedOnPolydisc hWeightedBoundProperties η hR (isBoundedOnPolydisc_coeffInSecondBlock hWeightedBoundProperties η hR (isBoundedOnPolydisc_gaussNorm hWeightedBoundProperties η hR F.2) m)

end
end Desingularization.SemistableReduction.CubeTranslations.SmallFiberBallsInvariant
