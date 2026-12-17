import Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials.ComponentProducts
import Desingularization.WeakFactorization.MonomialTowers.MonomialDecompositions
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

theorem spanIn_iUnion_singleton {R : Subalgebra k K} {m : ℕ} (sel : Fin m → K) (T : Set K)
    (hsel : ∀ t, sel t ∈ T) (hT : ∀ x ∈ T, ∃ t, sel t = x) :
    _root_.Desingularization.LogRegularModels.spanIn R (⋃ t, _root_.Desingularization.LogRegularModels.spanIn R {sel t}) = _root_.Desingularization.LogRegularModels.spanIn R T := by
  have hT' : (⋃ t, ({sel t} : Set K)) = T := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, rfl⟩
      exact hsel t
    · intro hx
      obtain ⟨t, ht⟩ := hT x hx
      exact ⟨t, ht.symm⟩
  unfold _root_.Desingularization.LogRegularModels.spanIn
  congr 1
  rw [Submodule.span_iUnion, ← hT', Submodule.span_iUnion]
  simp only [Submodule.span_span]

end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

theorem exists_principal_monomial_families_of_local_generators : LocalMonomialGeneratorsDecomposition k := by
  unfold LocalMonomialGeneratorsDecomposition
  intro K _ _ X π F Z hX hZX hloc
  choose! A S hA hAX hRA hSf hS using hloc
  obtain ⟨s, hsf, hsP, hVs⟩ :=
    Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties.exists_finite_chart_cover_of_subset
      (Desingularization.SemistableReduction.BirationalAlgebra.subalgebraSpectrumProperties k) hX.is_variety
      (V := ⋃ R ∈ Z, _root_.Desingularization.LogRegularModels.spec (A R))
      (by
        intro R' hR'
        obtain ⟨R, hR, hR'A⟩ := Set.mem_iUnion₂.1 hR'
        exact hAX R hR hR'A)
      (fun B => ∃ R ∈ Z, A R = B)
      (by
        intro R' hR'
        obtain ⟨R, hR, hR'A⟩ := Set.mem_iUnion₂.1 hR'
        refine ⟨A R, hA R hR, ⟨R, hR, rfl⟩, hR'A, ?_⟩
        intro x hx
        exact Set.mem_iUnion₂.2 ⟨R, hR, hx⟩)
  obtain ⟨N, e, he⟩ := hsf.fin_embedding
  have hrep : ∀ α : Fin N, ∃ R ∈ Z, A R = e α := fun α =>
    (hsP (e α) (by rw [← he]; exact Set.mem_range_self α)).2
  choose rep hrepZ hrepA using hrep
  have hgen : ∀ α : Fin N, ∃ (m : ℕ) (g : Fin m ↪ K), Set.range g = S (rep α) := fun α =>
    (hSf (rep α) (hrepZ α)).fin_embedding
  choose m g hg using hgen
  obtain ⟨l, hnd, hl⟩ := exists_list_components (birational_algebra_facts k) hX
  have hlb : ∀ ξ ∈ l, ξ ∈ boundaryComponents X π := fun ξ hξ => (hl ξ).1 hξ
  refine ⟨N, m, fun α t => componentProduct l
    (fun ξ => (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (g α t)).toNat), ?_, ?_⟩
  · intro α t
    exact ⟨isCoherentIdeal_componentProduct (birational_algebra_facts k) hX _ l hlb,
      fun R hR => componentProduct_isPrincipalAt_and_isMonomial (birational_algebra_facts k) hX _ l hnd hlb hR⟩
  · intro R hR
    have hRV : R ∈ ⋃ R ∈ Z, _root_.Desingularization.LogRegularModels.spec (A R) :=
      Set.mem_iUnion₂.2 ⟨R, hR, hRA R hR⟩
    rw [hVs] at hRV
    obtain ⟨B, hBs, hRB⟩ := Set.mem_iUnion₂.1 hRV
    rw [← he] at hBs
    obtain ⟨α, rfl⟩ := hBs
    refine ⟨α, ?_⟩
    have hRα : R ∈ _root_.Desingularization.LogRegularModels.spec (A (rep α)) := by
      rw [hrepA]
      exact hRB
    obtain ⟨hSm, hFR⟩ := hS (rep α) (hrepZ α) R hRα hR
    have hJ : ∀ t, componentProduct l
        (fun ξ => (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.ord π ξ (g α t)).toNat) R =
        _root_.Desingularization.LogRegularModels.spanIn R {g α t} := fun t =>
      componentProduct_ord_eq (birational_algebra_facts k) hX l hnd hl (hZX hR)
        (hSm (by rw [← hg α]; exact Set.mem_range_self t))
    rw [hFR]
    unfold sumIdeal
    simp only [hJ]
    exact (spanIn_iUnion_singleton (g α) (S (rep α)) (fun t => by rw [← hg α]; exact Set.mem_range_self t)
      (fun x hx => by rw [← hg α] at hx; exact hx)).symm

end Desingularization.WeakFactorization.MonomialTowers.GlobalMonomials
