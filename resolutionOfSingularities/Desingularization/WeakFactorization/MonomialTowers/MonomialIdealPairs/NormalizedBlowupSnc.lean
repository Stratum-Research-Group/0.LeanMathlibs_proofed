import Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs.Pullbacks
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.DvrNonunitRadicalSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrdersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
open Desingularization.SemistableReduction.BallPresentations

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mulIdeal_eq_of_one_mem {π C : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {ζ : Subalgebra k K} (hπ : _root_.Desingularization.LogRegularModels.spanIn ζ (π ζ) = π ζ) (h1 : (1 : K) ∈ C ζ)
    (hC : C ζ ⊆ ζ) : Desingularization.SemistableReduction.BallPresentations.mulIdeal π C ζ = π ζ := by
  ext x
  show x ∈ Submodule.span ζ {f | ∃ a ∈ π ζ, ∃ b ∈ C ζ, f = a * b} ↔ x ∈ π ζ
  constructor
  · intro hx
    rw [← hπ]
    show x ∈ Submodule.span ζ (π ζ)
    refine (Submodule.span_le.mpr ?_) hx
    rintro f ⟨a, ha, b, hb, rfl⟩
    have hbz : b ∈ ζ := hC hb
    have hab : a * b = (⟨b, hbz⟩ : ζ) • a := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [hab]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
  · intro hx
    exact Submodule.subset_span ⟨x, hx, 1, h1, (mul_one x).symm⟩

private theorem isNormalVariety_of_snc {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) :
    _root_.Desingularization.LogRegularModels.IsNormalVariety X := by
  obtain ⟨h, -, -, -⟩ := hX
  exact h

private theorem dominates_self (ζ : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates ζ ζ := by
  unfold _root_.Desingularization.LogRegularModels.Dominates
  exact ⟨le_rfl, subset_rfl⟩

variable [Desingularization.PerfectBaseField k] (F : BirationalAlgebraFacts k)
include F

private theorem eq_of_dominates_of_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {R ζ : Subalgebra k K}
    (hR : R ∈ X) (hζ : ζ ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates ζ R) : R = ζ := by
  have hXv := isNormalVariety_of_snc hX
  have hloc := isLocalSubalgebra_of_mem F.subalgebra_spectrum F.normal_variety hXv hζ
  exact F.normal_variety.dom_eq hXv hR hζ hloc hd (dominates_self ζ)

private theorem pullback_eq_spanIn_of_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ζ : Subalgebra k K}
    (hζ : ζ ∈ X) : _root_.Desingularization.LogRegularModels.pullback X J ζ = _root_.Desingularization.LogRegularModels.spanIn ζ (J ζ) := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    rwa [eq_of_dominates_of_mem F hX hR hζ hd] at hf
  · intro hf
    exact ⟨ζ, hζ, dominates_self ζ, hf⟩

private theorem pullback_eq_self_of_coherent {X : _root_.Desingularization.LogRegularModels.Model k K} {π J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    (hJ : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J) {ζ : Subalgebra k K} (hζ : ζ ∈ X) : _root_.Desingularization.LogRegularModels.pullback X J ζ = J ζ := by
  rw [pullback_eq_spanIn_of_mem F hX hζ]
  obtain ⟨A, hA, hζA, hAX⟩ := F.normal_variety.pt (isNormalVariety_of_snc hX) hζ
  obtain ⟨S, -, -, -, hS⟩ := hJ A hA hAX
  rw [hS ζ hζA]
  exact spanIn_spanIn le_rfl S

private theorem pullback_mulIdeal_eq_of_one_mem {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π)
    {ξ η ζ : Subalgebra k K} (hζ : ζ ∈ X) (h1 : (1 : K) ∈ intersectionCentre ξ η ζ) :
    _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η)) ζ = π ζ := by
  have hπ : _root_.Desingularization.LogRegularModels.spanIn ζ (π ζ) = π ζ := by
    rw [← pullback_eq_spanIn_of_mem F hX hζ]
    exact pullback_self F hX hζ
  rw [pullback_eq_spanIn_of_mem F hX hζ, mulIdeal_eq_of_one_mem hπ h1 (intersectionCentre_subset ξ η ζ), hπ]

private theorem one_mem_centre_at_left {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K}
    (hξ : ξ ∈ boundaryComponents X π) (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η) :
    (1 : K) ∈ intersectionCentre ξ η ξ := by
  apply one_mem_intersectionCentre_of_not_le
  rintro ⟨-, h⟩
  exact hne (eq_of_boundaryComponents_le F hX hξ hη h).symm

private theorem one_mem_centre_at_right {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K}
    (hξ : ξ ∈ boundaryComponents X π) (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η) :
    (1 : K) ∈ intersectionCentre ξ η η := by
  apply one_mem_intersectionCentre_of_not_le
  rintro ⟨h, -⟩
  exact hne (eq_of_boundaryComponents_le F hX hη hξ h)

section
variable (hP : PermissibleBlowup k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) {ξ η : Subalgebra k K}
  (hξ : ξ ∈ boundaryComponents X π) (hη : η ∈ boundaryComponents X π) (hne : ξ ≠ η)
include hP hX hξ hη hne

theorem normalizedBlowup_snc : SncSpace (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) := by
  exact (hP K X π _ hX (permissible_intersectionCentre F hX hξ hη hne)).1

theorem mem_normalizedBlowup_of_one_mem_centre {R : Subalgebra k K} (hR : R ∈ X) (h1 : (1 : K) ∈ intersectionCentre ξ η R) :
    R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η) ∧ ∀ R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η), _root_.Desingularization.LogRegularModels.Dominates R' R → R' = R := by
  exact (hP K X π _ hX (permissible_intersectionCentre F hX hξ hη hne)).2 R hR h1

theorem one_mem_centre_of_component_mem_base {ζ : Subalgebra k K} (hζ : ζ ∈ boundaryComponents (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))))
    (hζX : ζ ∈ X) : (1 : K) ∈ intersectionCentre ξ η ζ := by
  by_contra h1
  have hle : ζ ≤ ξ ∧ ζ ≤ η := by
    by_contra hn
    exact h1 (one_mem_intersectionCentre_of_not_le hn)
  have hY := normalizedBlowup_snc F hP hX hξ hη hne
  have hperm := hP K X π _ hX (permissible_intersectionCentre F hX hξ hη hne)
  have key : ∀ θ ∈ boundaryComponents X π, (1 : K) ∈ intersectionCentre ξ η θ →
      θ ∈ boundaryComponents (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η))
        (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) := by
    intro θ hθ h1θ
    have hθX : θ ∈ X := hθ.1
    have hθc := hθ.2
    simp only [boundaryComponents, Set.mem_ofPred_eq]
    refine ⟨(hperm.2 θ hθX h1θ).1, ?_⟩
    rw [isBoundaryComponent_congr (pullback_mulIdeal_eq_of_one_mem F hX hθX h1θ)]
    exact hθc
  have e1 := eq_of_boundaryComponents_le F hY hζ (key ξ hξ (one_mem_centre_at_left F hX hξ hη hne)) hle.1
  have e2 := eq_of_boundaryComponents_le F hY hζ (key η hη (one_mem_centre_at_right F hX hξ hη hne)) hle.2
  exact hne (e1.trans e2.symm)

theorem pullback_boundary_eq_of_one_mem {ζ : Subalgebra k K} (hζX : ζ ∈ X) (h1 : (1 : K) ∈ intersectionCentre ξ η ζ) :
    _root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η)) ζ = π ζ := by
  exact pullback_mulIdeal_eq_of_one_mem F hX hζX h1

theorem blowup_component_mem_base {ζ : Subalgebra k K} (hζ : ζ ∈ boundaryComponents (_root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))))
    (hζX : ζ ∈ X) : ζ ∈ boundaryComponents X π ∧
      ∀ J : _root_.Desingularization.LogRegularModels.IdealSheaf k K, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X J → exponent (_root_.Desingularization.LogRegularModels.pullback X (Desingularization.SemistableReduction.BallPresentations.mulIdeal π (intersectionCentre ξ η))) (_root_.Desingularization.LogRegularModels.pullback X J) ζ = exponent π J ζ := by
  have h1 := one_mem_centre_of_component_mem_base F hP hX hξ hη hne hζ hζX
  have hpb := pullback_mulIdeal_eq_of_one_mem F hX hζX h1
  have hζc := hζ.2
  refine ⟨?_, ?_⟩
  · simp only [boundaryComponents, Set.mem_ofPred_eq]
    refine ⟨hζX, ?_⟩
    rwa [isBoundaryComponent_congr hpb] at hζc
  · intro J hJ
    exact exponent_congr hpb (pullback_eq_self_of_coherent F hX hJ hζX)

theorem exists_dominated_point_in_both_components {ζ : Subalgebra k K} (hζ : ζ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (hζX : ζ ∉ X) :
    ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates ζ R ∧ R ≤ ξ ∧ R ≤ η := by
  obtain ⟨R, hR, hd⟩ := exists_dominated_of_mem_normalizedBlowup hζ
  refine ⟨R, hR, hd, ?_⟩
  by_contra hn
  have h1 := one_mem_intersectionCentre_of_not_le hn
  have heq : ζ = R := (mem_normalizedBlowup_of_one_mem_centre F hP hX hξ hη hne hR h1).2 ζ hζ hd
  exact hζX (heq ▸ hR)

theorem le_both_of_dominates_exceptional {R' ζ : Subalgebra k K} (hR' : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (hζ : ζ ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X (intersectionCentre ξ η)) (hζX : ζ ∉ X)
    (hR'ζ : R' ≤ ζ) {R : Subalgebra k K} (hR : R ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R) : R ≤ ξ ∧ R ≤ η := by
  by_contra hn
  have h1 := one_mem_intersectionCentre_of_not_le hn
  obtain ⟨hRY, huniq⟩ := mem_normalizedBlowup_of_one_mem_centre F hP hX hξ hη hne hR h1
  have hR'R : R' = R := huniq R' hR' hd
  rw [hR'R] at hR'ζ
  have hYv := isNormalVariety_of_snc (normalizedBlowup_snc F hP hX hξ hη hne)
  have hspec : ζ ∈ _root_.Desingularization.LogRegularModels.spec R := (F.normal_variety.gen hYv hRY).2 ⟨hζ, hR'ζ⟩
  exact hζX ((F.normal_variety.gen (isNormalVariety_of_snc hX) hR).1 hspec).1

end
end
end Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs
