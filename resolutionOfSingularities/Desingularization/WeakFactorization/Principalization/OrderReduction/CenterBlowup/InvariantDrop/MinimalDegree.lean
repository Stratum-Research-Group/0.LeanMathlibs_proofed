import Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop.ActiveParameters
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BlowupDominationSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.PrincipalBlowupDominationSupplement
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
namespace Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization.MonomialTowers Desingularization.WeakFactorization.MonomialTowers.InvariantRounds Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sum_eq_apply_of_forall_eq {r : ℕ} {i : Fin r} (hall : ∀ a : Fin r, a = i) (b : Fin r → ℕ) : ∑ a, b a = b i := by
  refine Finset.sum_eq_single i (fun a _ ha => absurd (hall a) ha) (fun h => absurd (Finset.mem_univ i) h)

theorem minDegree_le {r : ℕ} {S : Set (Fin r → ℕ)} {b : Fin r → ℕ} (hb : b ∈ S) : minTotalDegree S ≤ ∑ a, b a := by
  exact Nat.sInf_le ⟨b, hb, rfl⟩

theorem minDegree_mem {r : ℕ} {S : Set (Fin r → ℕ)} (h : S.Nonempty) : ∃ b ∈ S, minTotalDegree S = ∑ a, b a := by
  obtain ⟨b, hb, hbeq⟩ := Nat.sInf_mem (h.image (fun b : Fin r → ℕ => ∑ a, b a))
  exact ⟨b, hb, hbeq.symm⟩

theorem le_minDegree {r : ℕ} {S : Set (Fin r → ℕ)} (h : S.Nonempty) {m : ℕ} (hm : ∀ b ∈ S, m ≤ ∑ a, b a) :
    m ≤ minTotalDegree S := by
  obtain ⟨b, hb, hbeq⟩ := minDegree_mem h
  rw [hbeq]
  exact hm b hb

theorem residualDegree_lower_bound {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (P : LogMonomialPresentation π II R) {i : Fin P.coordinates.r}
    (hall : ∀ a : Fin P.coordinates.r, a = i) (hA : ∀ j, j ∈ hullIndices P) {μ : Fin P.coordinates.r → ℕ}
    (hle : ∀ b ∈ P.initialSize ∪ ⋃ j, P.size j, μ ≤ b) (hμ : ∃ j, μ ∈ P.size j) (h0 : μ ∉ P.initialSize) (hne : (residualExponents P).Nonempty) :
    ∃ b0 ∈ P.initialSize, minTotalDegree (residualExponents P) = b0 i ∧ μ i + 1 ≤ b0 i ∧ b0 i - μ i ≤ residualDegree P := by
  have hres : residualExponents P = P.initialSize := by
    unfold residualExponents
    ext b
    simp only [Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro (hb | ⟨j, hj, _⟩)
      · exact hb
      · exact absurd (hA j) hj
    · exact fun hb => Or.inl hb
  obtain ⟨b0, hb0, hmin⟩ := minDegree_mem hne
  have hb0' : b0 ∈ P.initialSize := hres ▸ hb0
  have hsum : ∀ c : Fin P.coordinates.r → ℕ, ∑ a, c a = c i := fun c => sum_eq_apply_of_forall_eq hall c
  have hμle : μ ≤ b0 := hle b0 (Or.inl hb0')
  have hlt : μ i + 1 ≤ b0 i := by
    have hne' : μ i ≠ b0 i := by
      intro heq
      apply h0
      have : μ = b0 := funext fun a => by rw [hall a]; exact heq
      exact this ▸ hb0'
    exact Nat.succ_le_of_lt (lt_of_le_of_ne (hμle i) hne')
  refine ⟨b0, hb0', by rw [hmin, hsum], hlt, ?_⟩
  obtain ⟨j, hj⟩ := hμ
  have hμmem : μ ∈ P.initialSize ∪ ⋃ j, P.size j := Or.inr (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have hlow : minTotalDegree (P.initialSize ∪ ⋃ j, P.size j) ≤ μ i := by
    rw [← hsum μ]
    exact minDegree_le hμmem
  unfold residualDegree
  rw [hmin, hsum]
  exact Nat.sub_le_sub_left hlow _

private theorem span_le_of_unit_multiples {z : Subalgebra k K} {S S' : Set K}
    (h : ∀ x ∈ S, ∃ w x', _root_.Desingularization.LogRegularModels.IsUnitIn z w ∧ x' ∈ S' ∧ x = w * x') :
    Submodule.span z S ≤ Submodule.span z S' := by
  rw [Submodule.span_le]
  intro x hx
  obtain ⟨w, x', hw, hx', rfl⟩ := h x hx
  have hmem : (⟨w, hw.1⟩ : z) • x' ∈ Submodule.span z S' := Submodule.smul_mem _ _ (Submodule.subset_span hx')
  rwa [Subalgebra.smul_def, smul_eq_mul] at hmem

theorem spanIn_eq_of_unit_multiples {z : Subalgebra k K} {S S' : Set K}
    (h1 : ∀ x ∈ S, ∃ w x', _root_.Desingularization.LogRegularModels.IsUnitIn z w ∧ x' ∈ S' ∧ x = w * x')
    (h2 : ∀ x' ∈ S', ∃ w x, _root_.Desingularization.LogRegularModels.IsUnitIn z w ∧ x ∈ S ∧ x' = w * x) : _root_.Desingularization.LogRegularModels.spanIn z S = _root_.Desingularization.LogRegularModels.spanIn z S' := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  exact le_antisymm (span_le_of_unit_multiples h1) (span_le_of_unit_multiples h2)

end

end Desingularization.WeakFactorization.Principalization.OrderReduction.CenterBlowup.InvariantDrop
