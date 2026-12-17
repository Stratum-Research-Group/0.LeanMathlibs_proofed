import Desingularization.WeakFactorization.ChamberResolution.ResolutionConditions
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
import Desingularization.SemistableReduction.LogChartAlgebra.ToricResolutionSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ChamberResolution
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.WeakFactorization.WeightedModels

universe u

theorem puncturedInterval_one : puncturedInterval 1 = ∅ := by
  ext x
  simp [puncturedInterval]
  omega

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mulSet_self {R : Subalgebra k K} {A : Set K} :
    _root_.Desingularization.LogRegularModels.spanIn R (pointwiseProduct A (R : Set K)) = _root_.Desingularization.LogRegularModels.spanIn R A := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨a, ha, b, hb, rfl⟩
    have hab : (⟨b, hb⟩ : R) • a = a * b := by
      simp only [Subalgebra.smul_def, smul_eq_mul]
      exact mul_comm _ _
    rw [← hab]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ha)
  · rw [Submodule.span_le]
    intro a ha
    exact Submodule.subset_span ⟨a, ha, 1, R.one_mem, (mul_one a).symm⟩

end

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

private theorem indexOne_spanIn_singleton_one (R : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.spanIn R ({1} : Set K) = (R : Set K) := by
  ext x
  simp only [Desingularization.LogRegularModels.spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩
    simp [Subalgebra.smul_def]
  · intro hx
    exact ⟨⟨x, hx⟩, by simp [Subalgebra.smul_def]⟩

private theorem indexOne_idealProduct_empty (a : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (R : Subalgebra k K) : idealProduct a ∅ R = (R : Set K) := by
  rw [idealProduct]
  convert indexOne_spanIn_singleton_one R using 2
  ext f
  constructor
  · rintro ⟨g, -, rfl⟩
    simp
  · intro hf
    rw [Set.mem_singleton_iff] at hf
    subst hf
    exact ⟨fun _ => 0, by simp, by simp⟩

theorem gradedProduct_eq_of_index_one {F : GradedExtension k K L} {C : Chamber F} (hN : chamberPeriod F C = 1) (R : Subalgebra k K) :
    idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) R = (R : Set K) := by
  rw [hN, puncturedInterval_one]
  exact indexOne_idealProduct_empty _ R

theorem chamberModel_eq_of_index_one [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {C : Chamber F} (hN : chamberPeriod F C = 1) :
    chamberModel F C (chamberPeriod F C) = C.space := by
  have h1 : idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C)) =
      Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal := by
    funext R
    exact gradedProduct_eq_of_index_one hN R
  unfold Desingularization.WeakFactorization.chamberModel
  change Desingularization.LogRegularModels.normalizedBlowup C.space
    (idealProduct (weightIdeal F C.charts) (puncturedInterval (chamberPeriod F C))) = C.space
  rw [h1]
  exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.PrincipalMonomialIdeals.normalizedBlowup_oneIdeal
    (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k)
    (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) C.isVariety_space

private theorem indexOne_radical_spanIn (R : Subalgebra k K) (X : Set K) :
    _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.spanIn R X) =
      _root_.Desingularization.LogRegularModels.radical R X := by
  unfold Desingularization.LogRegularModels.radical Desingularization.LogRegularModels.spanIn
  rw [Submodule.span_eq]

theorem radical_chamberIdeal_eq_of_index_one [Desingularization.PerfectBaseField k] {F : GradedExtension k K L} {C : Chamber F} (hN : chamberPeriod F C = 1) {R : Subalgebra k K}
    (hR : R ∈ C.space) : _root_.Desingularization.LogRegularModels.radical R (_root_.Desingularization.LogRegularModels.pullback C.space (chamberIdeal F C) R) = _root_.Desingularization.LogRegularModels.radical R (chamberBoundaryIdeal F C R) := by
  have hsp := Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k
  have hloc :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.isLocalSubalgebra_of_mem_variety
      hsp C.isVariety_space hR
  have hC : chamberIdeal F C R = _root_.Desingularization.LogRegularModels.spanIn R (chamberBoundaryIdeal F C R) := by
    have h2 : chamberIdeal F C R = _root_.Desingularization.LogRegularModels.spanIn R
        (pointwiseProduct (chamberBoundaryIdeal F C R) (R : Set K)) := by
      unfold chamberIdeal mulIdeal pointwiseProduct
      rw [gradedProduct_eq_of_index_one hN R]
    rw [h2, spanIn_mulSet_self]
  rw [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.NormalizedBlowupCharts.pull_eq_spanIn_of_dominates
      hsp C.isVariety_space hR hloc
      (Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.dominates_refl R),
    hC, indexOne_radical_spanIn, indexOne_radical_spanIn]

end

end Desingularization.WeakFactorization.ChamberResolution
