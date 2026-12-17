import Desingularization.WeakFactorization.ToricTowers.SpanSpreading.SpanSpreading
import Desingularization.WeakFactorization.WeightedModels.WeightIdealProduct
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.DegreeIdealCoherence
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.WeightedModels

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem mul_mem_of_mem_degree_neg {F : GradedExtension k K L} {A : Subalgebra k L} {l : ℤ} {h g : K} (hh : h ∈ degreePart F A (-l))
    (hg : g ∈ degreePart F A l) : h * g ∈ F.degreeZero A := by
  have ht : F.gradingElement ≠ 0 := gradingElement_ne_zero F
  have hh' : F.embedding h * F.gradingElement ^ (-l) ∈ A := hh
  have hg' : F.embedding g * F.gradingElement ^ l ∈ A := hg
  have hprod := A.mul_mem hh' hg'
  show F.embedding (h * g) ∈ A
  have key : F.embedding h * F.gradingElement ^ (-l) * (F.embedding g * F.gradingElement ^ l)
      = F.embedding (h * g) := by
    rw [map_mul, zpow_neg]
    field_simp
  rwa [key] at hprod

theorem mem_span_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {X : Set K} {z : K} (hz : z ∈ _root_.Desingularization.LogRegularModels.spanIn R X) :
    z ∈ _root_.Desingularization.LogRegularModels.spanIn R' X := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hz ⊢
  simp only [SetLike.mem_coe] at hz ⊢
  induction hz using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact zero_mem _
  | add y y' _ _ hy hy' => exact add_mem hy hy'
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), hle r.2⟩ : R') • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem span_subset_span_of_subset {R : Subalgebra k K} {G T : Set K} (h : G ⊆ _root_.Desingularization.LogRegularModels.spanIn R T) : _root_.Desingularization.LogRegularModels.spanIn R G ⊆ _root_.Desingularization.LogRegularModels.spanIn R T := by
  intro z hz
  unfold _root_.Desingularization.LogRegularModels.spanIn at hz h ⊢
  exact (Submodule.span_le.2 h) hz

end

end Desingularization.WeakFactorization.DegreeIdealCoherence

namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization Desingularization.WeakFactorization.WeightedModels Desingularization.WeakFactorization.DegreeIdealCoherence

universe u

private theorem mul_mem_spanIn_image {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K}
    {X : Set K} {y : K} (c : K) (hy : y ∈ _root_.Desingularization.LogRegularModels.spanIn R X) :
    c * y ∈ _root_.Desingularization.LogRegularModels.spanIn R ((c * ·) '' X) := by
  unfold _root_.Desingularization.LogRegularModels.spanIn at hy ⊢
  simp only [SetLike.mem_coe] at hy ⊢
  have h := Submodule.mem_map_of_mem (f := LinearMap.mulLeft R c) hy
  rw [← Submodule.span_image] at h
  exact h

theorem degreeIdeals_coherent (k : Type u) [Field k] [PerfectField k] : GradedPiecesCoherent k := by
  haveI : PerfectBaseField k := ⟨‹PerfectField k›⟩
  intro K L _ _ _ _ S _hS l x hx
  have hcov : S.fieldMap.IsCover S.wallSpace.base S.wallSpace.space S.wallSpace.charts := S.wallSpace.7
  have hnz := S.wallSpace.26
  obtain ⟨-, hch, -, hsp, -, -⟩ := hcov
  have hx' : x ∈ ⋃ A ∈ S.wallSpace.charts, _root_.Desingularization.LogRegularModels.spec (S.fieldMap.degreeZero A) := hsp ▸ hx
  obtain ⟨A, hA, hxA⟩ := Set.mem_iUnion₂.1 hx'
  have hw : ∀ m : ℤ, ∀ R ∈ _root_.Desingularization.LogRegularModels.spec (S.fieldMap.degreeZero A),
      weightIdeal S.fieldMap S.wallSpace.charts m R = _root_.Desingularization.LogRegularModels.spanIn R (degreePart S.fieldMap A m) := by
    intro m R hR
    rw [← spanIn_weightIdeal S.wallSpace.7 hA hR m]
    unfold weightIdeal
    exact (MonomialSpan.span_span _ _).symm
  have hex : ∀ m : ℤ, ∃ g ∈ degreePart S.fieldMap A m, g ≠ 0 := by
    intro m
    obtain ⟨f, hf, hf0⟩ := hnz m x hx
    rw [hw m x hxA] at hf
    by_contra hcon
    push Not at hcon
    exact hf0 (ChartColon.eq_zero_of_mem_span_of_forall_eq_zero hcon hf)
  obtain ⟨u, hu, hu0⟩ := hex (-l)
  obtain ⟨v, hv, hv0⟩ := hex l
  have hBaff : _root_.Desingularization.LogRegularModels.IsAffineChart (S.fieldMap.degreeZero A) := (hch A hA).2.2
  obtain ⟨T, hTfin, -, -, hT⟩ := ChartColon.exists_finite_colon_generators (subalgebraSpectrumProperties k) hBaff
    (T1 := ({1} : Set K)) (T2 := (u * ·) '' degreePart S.fieldMap A l) (Set.finite_singleton 1)
    ⟨u * v, ⟨v, hv, rfl⟩, mul_ne_zero hu0 hv0⟩
  refine ⟨S.fieldMap.degreeZero A, hBaff, hxA, ?_, (u⁻¹ * ·) '' T, hTfin.image _, ?_⟩
  · intro y hy
    rw [hsp]
    exact Set.mem_iUnion₂.2 ⟨A, hA, hy⟩
  · intro R hR
    have hBR : S.fieldMap.degreeZero A ≤ R := Localizations.le_of_mem_spec hR
    rw [hw l R hR]
    apply Set.Subset.antisymm
    · apply span_subset_span_of_subset
      intro g hg
      have h1 : u * g ∈ _root_.Desingularization.LogRegularModels.spanIn R ((u * ·) '' degreePart S.fieldMap A l) :=
        MonomialSpan.subset_span ⟨g, hg, rfl⟩
      have h2 : u * g ∈ R := hBR (mul_mem_of_mem_degree_neg hu hg)
      have h3 : u * g ∈ _root_.Desingularization.LogRegularModels.spanIn R T := by
        rw [← hT R hR]
        refine ⟨h2, fun t ht => ?_⟩
        rw [Set.mem_singleton_iff.1 ht, mul_one]
        exact h1
      have h4 := mul_mem_spanIn_image u⁻¹ h3
      rwa [inv_mul_cancel_left₀ hu0] at h4
    · apply span_subset_span_of_subset
      rintro _ ⟨s, hs, rfl⟩
      have h0 : s ∈ _root_.Desingularization.LogRegularModels.spanIn R T := MonomialSpan.subset_span hs
      rw [← hT R hR] at h0
      have h1 : s ∈ _root_.Desingularization.LogRegularModels.spanIn R ((u * ·) '' degreePart S.fieldMap A l) := by
        simpa using h0.2 1 rfl
      have h2 := mul_mem_spanIn_image u⁻¹ h1
      rwa [Set.image_image, show (fun g => u⁻¹ * (u * g)) = id from funext fun g => inv_mul_cancel_left₀ hu0 g,
        Set.image_id] at h2

end Desingularization.WeakFactorization.ToricTowers
