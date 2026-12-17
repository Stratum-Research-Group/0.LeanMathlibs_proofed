import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.PowerIdeals
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.ReesCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.IntegralityOfMembers
open Polynomial
open scoped Pointwise

section

section

variable {R : Type*} [CommRing R] {𝒜 : ℤ → Submodule ℤ R} [GradedRing 𝒜]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_mem_homogeneous_pow (r0 : ℕ) (hr0 : 1 ≤ r0) {w : R} (hw : IsUnit w) (hw0 : w ∈ 𝒜 (-(r0 : ℤ))) (J : Ideal R)
    (hJ : J.IsHomogeneous 𝒜) (m i : ℕ) {c : R} (hc : c ∈ J ^ (r0 * m * i)) :
    IsIntegral (reesAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0 ^ m)) (C c * X ^ i) := by
  have hc' := Ideal.pow_right_mono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.le_span_homogeneous J hJ) (r0 * m * i) hc
  have hc'' : c ∈ Submodule.span R ({g | g ∈ J ∧ SetLike.IsHomogeneousElem 𝒜 g} ^ (r0 * m * i)) := by
    rw [← Submodule.span_pow]; exact hc'
  clear hc hc'
  induction hc'' using Submodule.span_induction with
  | mem s hs =>
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.isIntegral_rees_of_pow_mem _ i r0 hr0 ?_
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.pow_mem_weightIdeal_pow_of_mem_setPow r0 hw hw0 J (r0 * m * i) s hs
    rwa [← pow_mul, show m * (i * r0) = r0 * m * i by ring]
  | zero => simp [isIntegral_zero]
  | add x y _ _ hx hy => rw [C_add, add_mul]; exact hx.add hy
  | smul a x _ hx =>
    rw [smul_eq_mul, C_mul, mul_assoc]
    refine IsIntegral.mul ?_ hx
    have hm : C a ∈ reesAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0 ^ m) := (reesAlgebra _).algebraMap_mem a
    exact isIntegral_algebraMap (R := reesAlgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.weightIdeal 𝒜 J r0 ^ m)) (A := R[X]) (x := ⟨_, hm⟩)

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegralClosure.IntegralityOfMembers
