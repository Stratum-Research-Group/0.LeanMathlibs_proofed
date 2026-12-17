import Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials.FromLocalGenerators
import Desingularization.SemistableReduction.LogChartAlgebra.StratumOrders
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
namespace Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.MonomialIdealPairs

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_mono_ring {A R : Subalgebra k K} (h : A ≤ R) {S : Set K} {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.spanIn A S) :
    x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  change x ∈ Submodule.span A S at hx
  change x ∈ Submodule.span R S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
    have key := Submodule.smul_mem (Submodule.span R S) (⟨(a : K), h a.2⟩ : R) hy
    simpa only [Subalgebra.smul_def] using key

theorem mem_spanIn_of_unit_mul_mem {A R : Subalgebra k K} (h : A ≤ R) {S : Set K} {x b : K} (hb : _root_.Desingularization.LogRegularModels.IsUnitIn R b)
    (hbx : b * x ∈ _root_.Desingularization.LogRegularModels.spanIn A S) : x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
  unfold Desingularization.LogRegularModels.IsUnitIn at hb
  obtain ⟨_, hb0, hbinv⟩ := hb
  have h1 := spanIn_mono_ring h hbx
  change b * x ∈ Submodule.span R S at h1
  change x ∈ Submodule.span R S
  have h2 := Submodule.smul_mem _ (⟨b⁻¹, hbinv⟩ : R) h1
  have h3 : (⟨b⁻¹, hbinv⟩ : R) • (b * x) = x := by
    rw [Subalgebra.smul_def]
    change b⁻¹ * (b * x) = x
    rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
  rwa [h3] at h2

theorem isUnitIn_of_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (b : ι → K) (hb : ∀ i ∈ s, b i ∈ R)
    (hU : _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, b i)) : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (b i) := by
  classical
  intro i hi
  unfold Desingularization.LogRegularModels.IsUnitIn at hU ⊢
  obtain ⟨_, h0, hinv⟩ := hU
  have hsplit : b i * ∏ j ∈ s.erase i, b j = ∏ j ∈ s, b j := Finset.mul_prod_erase s b hi
  have hbi0 : b i ≠ 0 := fun hz => h0 (by rw [← hsplit, hz, zero_mul])
  have hr0 : (∏ j ∈ s.erase i, b j) ≠ 0 := fun hz => h0 (by rw [← hsplit, hz, mul_zero])
  have hrest : (∏ j ∈ s.erase i, b j) ∈ R :=
    Subalgebra.prod_mem R (fun j hj => hb j (Finset.mem_of_mem_erase hj))
  have heq : (b i)⁻¹ = (b i * ∏ j ∈ s.erase i, b j)⁻¹ * ∏ j ∈ s.erase i, b j := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hr0, mul_one]
  refine ⟨hb i hi, hbi0, ?_⟩
  rw [heq, hsplit]
  exact Subalgebra.mul_mem R hinv hrest

theorem isUnitIn_prod {R : Subalgebra k K} {ι : Type*} (s : Finset ι) (b : ι → K) (h : ∀ i ∈ s, _root_.Desingularization.LogRegularModels.IsUnitIn R (b i)) :
    _root_.Desingularization.LogRegularModels.IsUnitIn R (∏ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    unfold Desingularization.LogRegularModels.IsUnitIn
    rw [Finset.prod_empty, inv_one]
    exact ⟨R.one_mem, one_ne_zero, R.one_mem⟩
  | @insert a s ha ih =>
    have ha' := h a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    unfold Desingularization.LogRegularModels.IsUnitIn at ha' ih' ⊢
    obtain ⟨h1, h2, h3⟩ := ha'
    obtain ⟨i1, i2, i3⟩ := ih'
    rw [Finset.prod_insert ha]
    refine ⟨R.mul_mem h1 i1, mul_ne_zero h2 i2, ?_⟩
    rw [mul_inv]
    exact R.mul_mem h3 i3

end

end Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
