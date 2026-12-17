import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints.Coordinates
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RealValuationCenterSupplement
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def powMulNonUnits (ξ : Subalgebra k K) (x : K) (m : ℕ) : Set K := {w | ∃ v ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ, w = x ^ m * v}

theorem add_mem_nonUnits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) {v w : K} (hv : v ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ)
    (hw : w ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ) : v + w ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
  have h := hB.nonU_add hL
  have h2 : v + w ∈ Submodule.span ξ (_root_.Desingularization.LogRegularModels.nonUnits ξ) :=
    Submodule.add_mem _ (Submodule.subset_span hv) (Submodule.subset_span hw)
  rw [← h]
  exact h2

theorem mul_mem_nonUnits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) {c v : K} (hc : c ∈ ξ)
    (hv : v ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ) : c * v ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ := by
  obtain ⟨hvR, hvU⟩ := hv
  refine ⟨ξ.mul_mem hc hvR, ?_⟩
  rintro ⟨-, hne, hinv⟩
  have hc0 : c ≠ 0 := left_ne_zero_of_mul hne
  have hv0 : v ≠ 0 := right_ne_zero_of_mul hne
  apply hvU
  refine ⟨hvR, hv0, ?_⟩
  have hvinv : v⁻¹ = c * (c * v)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
  rw [hvinv]
  exact ξ.mul_mem hc hinv

private theorem zero_mem_nonUnits' (ξ : Subalgebra k K) : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ :=
  ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩

theorem spanIn_subset_powMulNonUnits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) (x : K) (m : ℕ) {S : Set K}
    (hS : S ⊆ powMulNonUnits ξ x m) : _root_.Desingularization.LogRegularModels.spanIn ξ S ⊆ powMulNonUnits ξ x m := by
  intro z hz
  let P : Submodule ξ K :=
    { carrier := powMulNonUnits ξ x m
      add_mem' := by
        rintro a b ⟨v, hv, rfl⟩ ⟨w, hw, rfl⟩
        exact ⟨v + w, add_mem_nonUnits hB hL hv hw, by ring⟩
      zero_mem' := ⟨0, zero_mem_nonUnits' ξ, by ring⟩
      smul_mem' := by
        rintro c a ⟨v, hv, rfl⟩
        refine ⟨(c : K) * v, mul_mem_nonUnits hB hL c.2 hv, ?_⟩
        simp only [Subalgebra.smul_def, smul_eq_mul]
        ring }
  exact (Submodule.span_le.mpr hS : Submodule.span ξ S ≤ P) hz

theorem pow_notMem_powMulNonUnits {ξ : Subalgebra k K} {x : K} (hx : x ≠ 0) (m : ℕ) : x ^ m ∉ powMulNonUnits ξ x m := by
  rintro ⟨v, ⟨-, hvU⟩, hv⟩
  have hxm : x ^ m ≠ 0 := pow_ne_zero m hx
  have hv1 : v = 1 := by
    have h1 : x ^ m * v = x ^ m * 1 := by rw [mul_one]; exact hv.symm
    exact mul_left_cancel₀ hxm h1
  apply hvU
  rw [hv1]
  exact ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩

theorem pow_mem_powMulNonUnits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) {x : K} (hx : x ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ) {m n : ℕ}
    (h : m < n) : x ^ n ∈ powMulNonUnits ξ x m := by
  refine ⟨x ^ (n - m), ?_, ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, n - m = j + 1 := ⟨n - m - 1, by omega⟩
    rw [hj, pow_succ]
    exact mul_mem_nonUnits hB hL (ξ.pow_mem hx.1 j) hx
  · rw [← pow_add, Nat.add_sub_of_le h.le]

theorem pow_mul_mem_powMulNonUnits (hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k) {ξ : Subalgebra k K} (hL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra ξ) {x y : K} (hx : x ∈ ξ) (hy : y ∈ _root_.Desingularization.LogRegularModels.nonUnits ξ)
    {m n : ℕ} (h : m ≤ n) : x ^ n * y ∈ powMulNonUnits ξ x m := by
  refine ⟨x ^ (n - m) * y, mul_mem_nonUnits hB hL (ξ.pow_mem hx _) hy, ?_⟩
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]

theorem monomial_restrict_single {R R'' : Subalgebra k K} {πR πR'' : Set K} (C : _root_.Desingularization.LogRegularModels.LogCoordinates R πR) (C'' : _root_.Desingularization.LogRegularModels.LogCoordinates R'' πR'')
    (σ : Fin C''.r → Fin C.r) (l : Fin C.r) (i0 : Fin C''.r) (hall : ∀ i'', i'' = i0) (hσ : σ i0 = l)
    (he : ∀ i'', ((C''.e i'' : Kˣ) : K) = ((C.e (σ i'') : Kˣ) : K)) (b : Fin C.r → ℕ) :
    monomial C'' (b ∘ σ) = ((C.e l : Kˣ) : K) ^ (b l) := by
  unfold Desingularization.WeakFactorization.MonomialTowers.monomial
  rw [Fintype.prod_eq_single i0 (fun i hi => absurd (hall i) hi)]
  simp only [Function.comp_apply, he i0, hσ]

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.GenericPoints
