import Desingularization.SemistableReduction.CubeCharts.IntegralClosureIdealBounds
import Desingularization.FunctorialResolution.BlockChains.CubeCharts.SpanInHomogeneousIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u

section
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.map_mem_spanIn_singleton_of_mem_integralClosureIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (κ : K →ₐ[k] K') {Rc : Subalgebra k K} {R : Subalgebra k K'} (hRn : IsNormal R)
    (hRcR : ∀ x ∈ Rc, κ x ∈ R) {I : Set K} {h : K'} (hI : ∀ x ∈ I, κ x ∈ Desingularization.LogRegularModels.spanIn R {h}) :
    ∀ F ∈ Desingularization.LogRegularModels.integralClosureIdeal Rc I, κ F ∈ Desingularization.LogRegularModels.spanIn R {h} := by
  intro F hF
  rw [← hL.icl.princ hRn, hL.icl.val]
  intro O hO hRO
  have hRcO : Rc ≤ O.comap κ := fun x hx => hRO (hRcR x hx)
  have h1 := (hL.icl.val.1 hF) (O.comap κ) (isVal_comap κ hO) hRcO
  have h2 := map_mem_spanIn_image κ (O' := O.comap κ) (O := O) (fun x hx => hx) F h1
  refine spanIn_subset_of_subset_spanIn ?_ h2
  rintro _ ⟨x, hx, rfl⟩
  exact spanIn_subset_spanIn_of_le hRO (hI x hx)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.CubeTranslations.ExistsCubePointChart.toFun_le_mul_of_mem_integralClosureIdeal (hL : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {ζ : Desingularization.LogRegularModels.SeminormPoint k K} {Rc y : Subalgebra k K} {Ξ₁ : Desingularization.LogRegularModels.IdealSheaf k K} {j m : K}
    (hRcn : IsNormal Rc) (hcRc : ζ.HasCenter Rc) (hcy : ζ.HasCenter y) (hj : j ∈ Rc) (hj0 : j ≠ 0) (hm : m ∈ Rc)
    (hΞ : Ξ₁ Rc ⊆ Rc) (hyj : ∀ a ∈ Ξ₁ Rc, a / j ∈ y) :
    ∀ F ∈ Desingularization.LogRegularModels.integralClosureIdeal Rc (mulIdeal Ξ₁ (principalIdeal m) Rc), F ∈ Rc ∧ ζ.v F ≤ ζ.v j * ζ.v m := by
  intro F hF
  have hb := toFun_le_mul_of_mem_mulIdeal_principalIdeal hcRc hcy hj hj0 hm hΞ hyj
  have hsub : mulIdeal Ξ₁ (principalIdeal m) Rc ⊆ Rc := fun x hx => (hb x hx).1
  have hFR : F ∈ Rc := (hL.icl.sub hRcn hsub hF).1
  refine ⟨hFR, ?_⟩
  exact hL.icl.norm hcRc (fun x hx => hcRc.1 (hsub hx)) (hcRc.1 hFR) hF
    (mul_nonneg (ζ.nonneg _) (ζ.nonneg _)) (fun x hx => (hb x hx).2)
end
end Desingularization.SemistableReduction.CubeTranslations.ExistsCubePointChart
