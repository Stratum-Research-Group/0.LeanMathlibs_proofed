import Desingularization.WeakFactorization.WeightedModels.LocalizedChart
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WeightedModels
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization
open scoped Pointwise

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem spanIn_weightIdeal [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {B : _root_.Desingularization.LogRegularModels.Model k L} {W : _root_.Desingularization.LogRegularModels.Model k K} {charts : Set (Subalgebra k L)}
    (hc : F.IsCover B W charts) {A : Subalgebra k L} (hA : A ∈ charts) {R : Subalgebra k K}
    (hR : R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A)) (l : ℤ) : _root_.Desingularization.LogRegularModels.spanIn R (weightIdeal F charts l R) = _root_.Desingularization.LogRegularModels.spanIn R (degreePart F A l) := by
  obtain ⟨-, -, hB, -, -, hlast⟩ := id hc
  have hsub : ∀ A' ∈ charts, R ∈ _root_.Desingularization.LogRegularModels.spec (F.degreeZero A') →
      localizedChart F R A' ≤ localizedChart F R A := by
    intro A' hA' hR' x hx
    rw [Localizations.mem_iff_forall_mem_spec]
    intro Q hQ
    have hQA : Q ∈ _root_.Desingularization.LogRegularModels.spec A := mem_spec_of_mem_spec_localizedChart F hR hQ
    have hDQ : localizedChart F R A ≤ Q := Localizations.le_of_mem_spec hQ
    have hRQ : ∀ r ∈ R, F.embedding r ∈ Q := fun r hr => hDQ (embedding_mem_localizedChart F A hr)
    have hQB : Q ∈ B := by
      rw [hB]
      exact Set.mem_iUnion₂.2 ⟨A, hA, hQA⟩
    have hle : F.degreeZero A' ≤ F.degreeZero Q := fun y hy => hRQ y (Localizations.le_of_mem_spec hR' hy)
    have hA'Q : A' ≤ Q := Localizations.le_of_mem_spec (hlast A' hA' Q hQB hle)
    refine (Algebra.adjoin_le ?_) hx
    rintro y (⟨r, hr, rfl⟩ | hy)
    · exact hRQ r hr
    · exact hA'Q hy
  simp only [_root_.Desingularization.LogRegularModels.spanIn, weightIdeal, Submodule.span_eq]
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro g ⟨A', hA', hR', hg⟩
    exact mem_spanIn_degreePart F hR (hsub A' hA' hR' hg)
  · apply Submodule.span_mono
    intro g hg
    exact ⟨A, hA, hR, Algebra.subset_adjoin
      (Set.mem_union_right _ (show F.embedding g * F.gradingElement ^ l ∈ (A : Set L) from hg))⟩

theorem prod_zpow_eq_zpow_sum {x : L} (hx : x ≠ 0) (S : Finset ℤ) : ∏ l ∈ S, x ^ l = x ^ (∑ l ∈ S, l) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem prod_mem_degreeZero_of_sum_eq_zero {F : GradedExtension k K L} {A : Subalgebra k L} {S : Finset ℤ} (hS : ∑ l ∈ S, l = 0) {g : ℤ → K}
    (hg : ∀ l ∈ S, g l ∈ degreePart F A l) : ∏ l ∈ S, g l ∈ F.degreeZero A := by
  have ht : F.gradingElement ≠ 0 := gradingElement_ne_zero F
  have hmem : ∏ l ∈ S, (F.embedding (g l) * F.gradingElement ^ l) ∈ A :=
    Subalgebra.prod_mem A (fun l hl => hg l hl)
  rw [Finset.prod_mul_distrib, prod_zpow_eq_zpow_sum ht S, hS, zpow_zero, mul_one,
    ← map_prod F.embedding g S] at hmem
  exact hmem

end

end Desingularization.WeakFactorization.WeightedModels

namespace Desingularization.WeakFactorization
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels
open scoped Pointwise

universe u

theorem weight_ideal_product_is_ideal : WeightIdealProductIsIdeal.{u} := by
  intro k K L _ hperf _ _ _ _ F B W charts hc S hS hne
  have : Desingularization.PerfectBaseField k := ⟨hperf⟩
  have CIP := coherentIdealProperties_of_normalVarietyProperties (ChartProperties.subalgebraSpectrumProperties k)
    (ChartProperties.gradingProperties k) (ChartProperties.normalVarietyProperties k)
  obtain ⟨-, hcharts, -, hW, -, -⟩ := id hc
  apply CIP.loc
  intro R hRW
  have hR := hRW
  rw [hW] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  refine ⟨F.degreeZero A, ∏ l ∈ S, degreePart F A l, (hcharts A hA).2.2, hRA, ⟨?_, ?_⟩, ?_⟩
  · rw [← setOf_prod_eq_prod (fun l => degreePart F A l) S]
    rintro f ⟨g, hg, rfl⟩
    exact prod_mem_degreeZero_of_sum_eq_zero hS hg
  · intro R' hR'
    show _root_.Desingularization.LogRegularModels.spanIn R'
        {f | ∃ g : ℤ → K, (∀ l ∈ S, g l ∈ weightIdeal F charts l R') ∧ f = ∏ l ∈ S, g l} =
      _root_.Desingularization.LogRegularModels.spanIn R' (∏ l ∈ S, degreePart F A l)
    rw [setOf_prod_eq_prod (fun l => weightIdeal F charts l R') S]
    simp only [_root_.Desingularization.LogRegularModels.spanIn]
    rw [← Submodule.prod_span, ← Submodule.prod_span]
    exact congrArg _ (Finset.prod_congr rfl fun l _ => SetLike.coe_injective (spanIn_weightIdeal hc hA hR' l))
  · have hnz : ∀ l ∈ S, ∃ y ∈ degreePart F A l, y ≠ 0 := by
      intro l hl
      obtain ⟨f, hf, hf0⟩ := hne l hl R hRW
      by_contra hcon
      push Not at hcon
      have hsp : f ∈ _root_.Desingularization.LogRegularModels.spanIn R (degreePart F A l) := by
        rw [← spanIn_weightIdeal hc hA hRA l]
        exact Submodule.subset_span hf
      have hbot : Submodule.span (↥R) (degreePart F A l) = ⊥ := Submodule.span_eq_bot.2 hcon
      apply hf0
      have hsp' : f ∈ (Submodule.span (↥R) (degreePart F A l) : Set K) := hsp
      rw [hbot] at hsp'
      simpa using hsp'
    choose! g hg hg0 using hnz
    refine ⟨∏ l ∈ S, g l, ?_, Finset.prod_ne_zero_iff.2 hg0⟩
    rw [← setOf_prod_eq_prod (fun l => degreePart F A l) S]
    exact ⟨g, hg, rfl⟩

end Desingularization.WeakFactorization
