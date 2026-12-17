import Desingularization.WeakFactorization.ToricTowers.DominatedPoints
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization

universe u

section
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem span_span_of_le {R0 R : Subalgebra k K} (h : R0 ≤ R) (s : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (_root_.Desingularization.LogRegularModels.spanIn R0 s) = _root_.Desingularization.LogRegularModels.spanIn R s := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz => exact Submodule.subset_span hz
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      have e : (r • a : K) = ((⟨(r : K), h r.2⟩ : R) • a) := rfl
      rw [e]
      exact Submodule.smul_mem _ _ ha
  · exact Submodule.span_mono Submodule.subset_span

theorem chart_at_of_side_ok {S : WallSideData k K L} (h : S.Admissible) {x : Subalgebra k K} (hx : x ∈ S.wallSpace.space) :
    (S.chamberIndex x).IsChartAt S.fieldMap S.wallSpace x ∧ (S.chamberIndex x).IsNormalized S.bound' ∧
      ∀ j, IsVariableCoordinate (S.chamberIndex x) j → (S.chamberIndex x).weight (variableExponent (S.chamberIndex x) j) ∈ S.weights := by
  exact h.2.2.2.1 x hx

theorem side_index_pos (S : WallSideData k K L) : 0 < S.bound := by
  unfold WallSideData.bound
  exact S.wallSpace.21

theorem dominates_refl (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.Dominates R R := by
  exact ⟨le_rfl, subset_rfl⟩

theorem dominates_comp {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_exponent_of_mem_weights {S : WallSideData k K L} (h : S.Admissible) (hA : ∀ R : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → ∀ x ∈ S.wallSpace.space,
    _root_.Desingularization.LogRegularModels.Dominates R x → ∀ l, S.weightIdeal l R = chartWeightIdeal (S.chamberIndex x) l R) {x : Subalgebra k K} (hx : x ∈ S.wallSpace.space)
    (hxL : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra x) :
    ∀ l ∈ S.weights, ∃ m ∈ (S.chamberIndex x).exponentCone, (S.chamberIndex x).weight m = l := by
  intro l hl
  obtain ⟨f, hf, hf0⟩ := h.2.2.1 l hl x hx
  have hmem : f ∈ S.weightIdeal l x := by
    unfold WallSideData.weightIdeal _root_.Desingularization.LogRegularModels.pullback _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span ⟨x, hx, dominates_refl x, hf⟩
  rw [hA x hxL x hx (dominates_refl x) l] at hmem
  by_contra hne
  push Not at hne
  apply hf0
  have hempty : {m | m ∈ (S.chamberIndex x).exponentCone ∧ (S.chamberIndex x).weight m = l} = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact hne m
  unfold chartWeightIdeal _root_.Desingularization.LogRegularModels.spanIn at hmem
  rw [hempty, Set.image_empty, Submodule.span_empty] at hmem
  simpa using hmem

theorem graded_ideal_congr {aa aa' : ℤ → _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : ∀ l, aa l R = aa' l R) (N : ℕ) (sg : ℤ)
    (Sg : Finset ℤ) (w : ℤ) : gradedIdealSum aa N sg Sg w R = gradedIdealSum aa' N sg Sg w R := by
  unfold gradedIdealSum weightedSections
  simp only [h]

theorem pulledGradedIdeal_eq {S : WallSideData k K L} {T : MonomialTowers.BlowupTower S.restrictedSpace S.restrictedDivisor} {r : ℕ} {x R0 R : Subalgebra k K} (hD : ∀ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 → R1 = R0)
    (hA : ∀ R : Subalgebra k K, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R → ∀ x ∈ S.wallSpace.space, _root_.Desingularization.LogRegularModels.Dominates R x → ∀ l, S.weightIdeal l R = chartWeightIdeal (S.chamberIndex x) l R)
    (hx : x ∈ S.wallSpace.space) (hR0 : R0 ∈ T.last) (hR0L : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R0) (h1 : _root_.Desingularization.LogRegularModels.Dominates R R0) (h2 : _root_.Desingularization.LogRegularModels.Dominates R0 x)
    (a : ToricAnchor S T r x R0) (Sg : Finset ℤ) (w : ℤ) :
    pulledGradedIdeal S T Sg w R = coefficientIdeal (S.chamberIndex x) a.characterFamily.coefficient Sg w R := by
  have hset : {f | ∃ R1 ∈ T.last, _root_.Desingularization.LogRegularModels.Dominates R R1 ∧
      f ∈ gradedIdealSum S.weightIdeal S.bound S.sign Sg w R1} =
      gradedIdealSum S.weightIdeal S.bound S.sign Sg w R0 := by
    ext f
    constructor
    · rintro ⟨R1, hR1, hd, hf⟩
      rw [hD R1 hR1 hd] at hf
      exact hf
    · intro hf
      exact ⟨R0, hR0, h1, hf⟩
  have hcg : gradedIdealSum S.weightIdeal S.bound S.sign Sg w R0 =
      gradedIdealSum (chartWeightIdeal (S.chamberIndex x)) S.bound S.sign Sg w R0 :=
    graded_ideal_congr (hA R0 hR0L x hx h2) _ _ _ _
  unfold pulledGradedIdeal _root_.Desingularization.LogRegularModels.pullback
  rw [hset, hcg, a.5 Sg w]
  unfold coefficientIdeal
  exact span_span_of_le h1.1 _

end

end Desingularization.WeakFactorization.ToricTowers
