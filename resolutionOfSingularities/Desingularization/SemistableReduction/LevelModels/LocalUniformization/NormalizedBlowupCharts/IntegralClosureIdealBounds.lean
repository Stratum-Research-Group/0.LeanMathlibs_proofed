import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.GaussPointCubeHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.NormalizedBlowupCharts.MonomialIdealSumSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem map_mem_span_singleton_of_mem_integralClosureIdeal (hL : AlgebraicLemmas vk) (κ : K →ₐ[k] K') {Rc : Subalgebra vk.integer K} {R : Subalgebra vk.integer K'} (hRn : IsNormal R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R) {I : Set K} {h : K'} (hI : ∀ x ∈ I, κ x ∈ span R {h}) :
    ∀ F ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal Rc I, κ F ∈ span R {h} := by
  intro F hF
  rw [← hL.icl.princ hRn, hL.icl.val]
  intro O hO hRO
  have hRcO : Rc ≤ O.comap (κ.restrictScalars vk.integer) := fun x hx => hRO (hRcR x hx)
  have h1 := (hL.icl.val.1 hF) (O.comap (κ.restrictScalars vk.integer)) (isValuationSubalgebra_comap κ hO) hRcO
  have h2 := map_mem_span_image κ (O' := O.comap (κ.restrictScalars vk.integer)) (O := O) (fun x hx => hx) F h1
  refine span_subset_span_of_subset_span ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact span_subset_span_of_le hRO (hI x hx)

theorem toFun_mul (w : GlobalPrincipalization.SeminormPoint vk K) {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x * y) = w.v x * w.v y :=
  w.mul x hx y hy

theorem toFun_le_of_mem_idealMul_principalIdeal {ζ : GlobalPrincipalization.SeminormPoint vk K} {Rc y : Subalgebra vk.integer K} {Ξ₁ : IdealSheaf vk K} {j m : K} (hcRc : ζ.HasCenter Rc)
    (hcy : ζ.HasCenter y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc) (hΞ : Ξ₁ Rc ⊆ Rc)
    (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ x ∈ idealMul Ξ₁ (principalIdeal m) Rc, x ∈ Rc ∧ ζ.v x ≤ ζ.v j * ζ.v m := by
  refine toFun_le_of_mem_span ζ hcRc ?_ (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) ?_
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 hb
    exact Rc.mul_mem (hΞ ha) (Rc.mul_mem hr hm)
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.1 hb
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

theorem toFun_le_of_mem_integralClosureIdeal (hL : AlgebraicLemmas vk) {ζ : GlobalPrincipalization.SeminormPoint vk K} {Rc y : Subalgebra vk.integer K} {Ξ₁ : IdealSheaf vk K} {j m : K}
    (hRcn : IsNormal Rc) (hcRc : ζ.HasCenter Rc) (hcy : ζ.HasCenter y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc)
    (hΞ : Ξ₁ Rc ⊆ Rc) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ F ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal Rc (idealMul Ξ₁ (principalIdeal m) Rc), F ∈ Rc ∧ ζ.v F ≤ ζ.v j * ζ.v m := by
  intro F hF
  have hb := toFun_le_of_mem_idealMul_principalIdeal hcRc hcy hj hj0 hm hΞ hyj
  have hsub : idealMul Ξ₁ (principalIdeal m) Rc ⊆ Rc := fun x hx => (hb x hx).1
  have hFR : F ∈ Rc := (hL.icl.sub hRcn hsub hF).1
  exact ⟨hFR, hL.icl.norm hcRc (fun x hx => hcRc.1 (hsub hx)) (hcRc.1 hFR) hF
    (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (fun x hx => (hb x hx).2)⟩
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.ExistsCenterOfGaussPointOnCube
