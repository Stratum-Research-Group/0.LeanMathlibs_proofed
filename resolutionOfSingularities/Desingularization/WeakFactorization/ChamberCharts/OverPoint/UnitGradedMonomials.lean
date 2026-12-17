import Desingularization.WeakFactorization.ChamberCharts.WeightSlices
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.ChamberCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]
variable {F : GradedExtension k K L} {Y : _root_.Desingularization.LogRegularModels.Model k K} {I : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {Wd : Wall F Y I} {C : Chamber F}

theorem span_subset_of_le {R0 S : Subalgebra k K} (h : R0 ≤ S) {X : Set K} (hX : X ⊆ S) : _root_.Desingularization.LogRegularModels.spanIn R0 X ⊆ S := by
  let N : Submodule R0 K :=
    { carrier := S
      add_mem' := fun hx hy => S.add_mem hx hy
      zero_mem' := S.zero_mem
      smul_mem' := fun c x hx => by
        show (c : K) * x ∈ S
        exact S.mul_mem (h c.2) hx }
  have hle : Submodule.span R0 X ≤ N := Submodule.span_le.2 hX
  exact fun x hx => hle hx

theorem span_mono_ring {R0 R1 : Subalgebra k K} (h : R0 ≤ R1) {X : Set K} : _root_.Desingularization.LogRegularModels.spanIn R0 X ⊆ _root_.Desingularization.LogRegularModels.spanIn R1 X := by
  let N : Submodule R0 K :=
    { carrier := _root_.Desingularization.LogRegularModels.spanIn R1 X
      add_mem' := fun hx hy => (Submodule.span R1 X).add_mem hx hy
      zero_mem' := (Submodule.span R1 X).zero_mem
      smul_mem' := fun c x hx => by
        show (c : K) * x ∈ Submodule.span R1 X
        have hs := (Submodule.span R1 X).smul_mem (⟨c, h c.2⟩ : R1) hx
        rwa [Subalgebra.smul_def] at hs }
  have hle : Submodule.span R0 X ≤ N := Submodule.span_le.2 (fun x hx => Submodule.subset_span hx)
  exact fun x hx => hle hx

theorem mul_mem_span {R : Subalgebra k K} {X : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn R X) :
    r * x ∈ _root_.Desingularization.LogRegularModels.spanIn R X := by
  have hs := (Submodule.span R X).smul_mem (⟨r, hr⟩ : R) hx
  rwa [Subalgebra.smul_def] at hs

namespace OverPoint
variable {R1 R0 : Subalgebra k K} (o : OverPoint F Wd C R1 R0) {Ch : ToricChart k K}
variable (hadj : Wd.minus = C ∨ Wd.plus = C) (hd : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (hCh : Ch.IsChartAt F Wd R0)
include hadj hd hCh

theorem isUnitIn_embedding {c : K} (hc : _root_.Desingularization.LogRegularModels.IsUnitIn R1 c) : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding c) :=
  ⟨o.embedding_mem hc.1, (map_ne_zero_iff _ (embedding_injective F)).2 hc.2.1, by rw [← map_inv₀]; exact o.embedding_mem hc.2.2⟩

theorem exists_isUnitIn_gradedMonomial [Desingularization.PerfectBaseField k] {g : K} {w : ℤ} (hu : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding g * F.gradingElement ^ w)) :
    ∃ m ∈ weightSlice Ch (o.invertedIndices Ch) w, -m ∈ Ch.invertedCone (o.invertedIndices Ch) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (gradedMonomial F Ch m) := by
  obtain ⟨c, -, hcU, hcg⟩ := o.exists_unit_mul_mem_span hadj hd hCh hu.1
  have hu' : _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra (F.embedding (c * g) * F.gradingElement ^ w) := by
    rw [map_mul, mul_assoc]; exact isUnitIn_mul (o.isUnitIn_embedding hadj hd hCh hcU) hu
  obtain ⟨m, hm, hmU⟩ := _root_.Desingularization.WeakFactorization.ChamberCharts.exists_isUnitIn_gradedMonomial F Ch o.isLocalSubalgebra (fun r hr => o.embedding_mem (hd.1 hr)) (X := weightSlice Ch (o.invertedIndices Ch) w)
    (fun m hm => o.gradedMonomial_mem hadj hd hCh hm.1) (fun m hm => hm.2) hcg hu'
  exact ⟨m, hm, o.neg_mem_invertedCone_of_isUnitIn hadj hd hCh hm.1 hmU, hmU⟩

theorem monomial_mem_base [Desingularization.PerfectBaseField k] {m : Fin Ch.dim → ℤ} (hm : m ∈ weightSlice Ch (o.invertedIndices Ch) 0) : Ch.monomial m ∈ R1 := by
  apply o.mem_base_of_embedding_mem
  rw [← gradedMonomial_of_weight_eq_zero F Ch hm.2]; exact o.gradedMonomial_mem hadj hd hCh hm.1

theorem base_mem_spec_coneAlgebra [Desingularization.PerfectBaseField k] : R1 ∈ _root_.Desingularization.LogRegularModels.spec (Ch.adjoinMonomials (weightSlice Ch (o.invertedIndices Ch) 0)) := by
  have hO : Ch.center = R0 := hCh.1
  have hS : Ch.adjoinMonomials (weightSlice Ch (o.invertedIndices Ch) 0) ≤ R1 := by
    unfold ToricChart.adjoinMonomials
    refine Algebra.adjoin_le (Set.union_subset (by rw [hO]; exact hd.1) ?_)
    rintro _ ⟨m, hm, rfl⟩; exact o.monomial_mem_base hadj hd hCh hm
  have hR0S : R0 ≤ Ch.adjoinMonomials (weightSlice Ch (o.invertedIndices Ch) 0) := by
    exact fun x hx => Algebra.subset_adjoin (Set.mem_union_left _ (by rw [SetLike.mem_coe, hO]; exact hx))
  have hXS : Ch.monomial '' weightSlice Ch (o.invertedIndices Ch) 0 ⊆ Ch.adjoinMonomials (weightSlice Ch (o.invertedIndices Ch) 0) :=
    fun x hx => Algebra.subset_adjoin (Set.mem_union_right _ hx)
  refine (Desingularization.WeakFactorization.WallCharts.base_field_axioms k).spec_iff.2 ⟨isLocalSubalgebra_of_mem_spec o.base_mem_spec, hS, fun x hx => ?_⟩
  have hx' : F.embedding x * F.gradingElement ^ (0 : ℤ) ∈ o.localAlgebra := by rw [zpow_zero, mul_one]; exact o.embedding_mem hx
  obtain ⟨c, hc, hcU, hcx⟩ := o.exists_unit_mul_mem_span hadj hd hCh hx'
  refine ⟨c * x, span_subset_of_le hR0S hXS hcx, c, span_subset_of_le hR0S hXS hc, hcU, ?_⟩
  field_simp [hcU.2.1]

theorem degreeIdeal_eq_span [Desingularization.PerfectBaseField k] (l : ℤ) : weightIdeal F C.charts l R1 = _root_.Desingularization.LogRegularModels.spanIn R1 (Ch.monomial '' weightSlice Ch (o.invertedIndices Ch) l) := by
  apply Set.Subset.antisymm
  · unfold weightIdeal _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro g ⟨A2, hA2, hR1A2, hg⟩
    have hRA2 : o.localAlgebra ∈ _root_.Desingularization.LogRegularModels.spec A2 := mem_spec_of_mem_chamber hA2 o.localAlgebra_mem_chamber (by rw [o.contraction_localAlgebra]; exact le_of_mem_spec hR1A2)
    have hx : F.embedding g * F.gradingElement ^ l ∈ o.localAlgebra := by
      refine Algebra.adjoin_le (Set.union_subset ?_ (le_of_mem_spec hRA2)) hg
      rintro _ ⟨r, hr, rfl⟩; exact o.embedding_mem hr
    obtain ⟨c, -, hcU, hcg⟩ := o.exists_unit_mul_mem_span hadj hd hCh hx
    have e : g = c⁻¹ * (c * g) := by field_simp [hcU.2.1]
    rw [e]
    exact mul_mem_span hcU.2.2 (span_mono_ring hd.1 hcg)
  · unfold weightIdeal _root_.Desingularization.LogRegularModels.spanIn
    rw [SetLike.coe_subset_coe, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    apply Submodule.subset_span
    obtain ⟨g', hg', a, ha, -, e⟩ := o.exists_eq_unit_mul_of_hasWeight (o.gradedMonomial_mem hadj hd hCh hm.1) (hasWeight_gradedMonomial F Ch m)
    refine ⟨o.chartAlgebra, o.chartAlgebra_mem_charts, o.base_mem_spec, ?_⟩
    have e' : F.embedding (Ch.monomial m) * F.gradingElement ^ l = gradedMonomial F Ch m := by unfold gradedMonomial; rw [hm.2]
    rw [e', e]
    exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ ⟨g', hg'.1, rfl⟩))
      (Algebra.subset_adjoin (Set.mem_union_right _ ha))

end OverPoint

end Desingularization.WeakFactorization.ChamberCharts
