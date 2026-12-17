import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChartConditions
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.SpanInMonomialIdealSum
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_spanIn_singleton_of_mem_integralClosureIdeal (hL : CommutativeAlgebraHypotheses k) (κ : K →ₐ[k] K') {Rc : Subalgebra k K} {R : Subalgebra k K'} (hRn : IsNormal R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R) {I : Set K} {h : K'} (hI : ∀ x ∈ I, κ x ∈ spanIn R {h}) :
    ∀ F ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc I, κ F ∈ spanIn R {h} := by
  intro F hF
  rw [← hL.icl.princ hRn, hL.icl.val]
  intro O hO hRO
  have hRcO : Rc ≤ O.comap κ := fun x hx => hRO (hRcR x hx)
  have h1 := (hL.icl.val.1 hF) (O.comap κ) (isVal_comap κ hO) hRcO
  have h2 := map_mem_spanIn_image κ (O' := O.comap κ) (O := O) (fun x hx => hx) F h1
  refine spanIn_subset_spanIn_of_subset_spanIn ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact spanIn_subset_spanIn_of_le hRO (hI x hx)

theorem toFun_mul (w : GlobalPresentations.SeminormPoint k K) {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x * y) = w.v x * w.v y :=
  w.mul x hx y hy

theorem toFun_le_mul_of_mem_mulIdeal_principalIdeal {ζ : GlobalPresentations.SeminormPoint k K} {Rc y : Subalgebra k K} {Ξ₁ : IdealSheaf k K} {j m : K} (hcRc : ζ.HasCenterOn Rc)
    (hcy : ζ.HasCenterOn y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc) (hΞ : Ξ₁ Rc ⊆ Rc)
    (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ x ∈ mulIdeal Ξ₁ (principalIdeal m) Rc, x ∈ Rc ∧ ζ.v x ≤ ζ.v j * ζ.v m := by
  refine mem_and_toFun_le_of_mem_spanIn ζ hcRc ?_ (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    exact Rc.mul_mem (hΞ ha) (Rc.mul_mem hr hm)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.1 hb
    have hR := hcRc.1
    have hay : a / j ∈ ζ.R := hcy.1 (hyj a ha)
    have e : a = a / j * j := by field_simp
    have hva : ζ.v a ≤ ζ.v j := by
      rw [e, toFun_mul ζ hay (hR hj)]
      exact mul_le_of_le_one_left (ζ.nonneg _) ((hcy.2 _ (hyj a ha)).1)
    rw [toFun_mul ζ (hR (hΞ ha)) (hR (Rc.mul_mem hr hm)), toFun_mul ζ (hR hr) (hR hm)]
    have hvr : ζ.v r ≤ 1 := (hcRc.2 r hr).1
    calc ζ.v a * (ζ.v r * ζ.v m) ≤ ζ.v j * (1 * ζ.v m) := by
          apply mul_le_mul hva (mul_le_mul_of_nonneg_right hvr (ζ.nonneg _))
            (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (ζ.nonneg _)
      _ = ζ.v j * ζ.v m := by ring

theorem toFun_le_mul_of_mem_integralClosureIdeal (hL : CommutativeAlgebraHypotheses k) {ζ : GlobalPresentations.SeminormPoint k K} {Rc y : Subalgebra k K} {Ξ₁ : IdealSheaf k K} {j m : K}
    (hRcn : IsNormal Rc) (hcRc : ζ.HasCenterOn Rc) (hcy : ζ.HasCenterOn y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc)
    (hΞ : Ξ₁ Rc ⊆ Rc) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ F ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rc (mulIdeal Ξ₁ (principalIdeal m) Rc), F ∈ Rc ∧ ζ.v F ≤ ζ.v j * ζ.v m := by
  intro F hF
  have hb := toFun_le_mul_of_mem_mulIdeal_principalIdeal hcRc hcy hj hj0 hm hΞ hyj
  have hsub : mulIdeal Ξ₁ (principalIdeal m) Rc ⊆ Rc := fun x hx => (hb x hx).1
  have hFR : F ∈ Rc := (hL.icl.sub hRcn hsub hF).1
  exact ⟨hFR, hL.icl.norm hcRc (fun x hx => hcRc.1 (hsub hx)) (hcRc.1 hFR) hF
    (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (fun x hx => (hb x hx).2)⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCenterOfGaussPointOnCube
