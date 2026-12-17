import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.LaurentMonomialNorms
import Desingularization.SemistableReduction.StableCharts.GaussTupleHeadTailRadii
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open Set IntermediateField
open scoped NNReal

namespace Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
open Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.LocalMonomialization Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.SemistableReduction.EquivariantActions.ShiftAction

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem essFiniteType_sup_adjoin_of_finite {K : IntermediateField k Ω} (hK : Algebra.EssFiniteType k K)
    (S : Set Ω) (hS : S.Finite) :
    Algebra.EssFiniteType k (K ⊔ adjoin k S : IntermediateField k Ω) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite hS))

theorem adjoinTuple_succ (K : IntermediateField k (Ω)) {n : ℕ} (T : Fin (n + 1) → Ω) :
    adjoinTuple K T = adjoinTuple K (Fin.tail T) ⊔ k⟮T 0⟯ := by
  have hr : Set.range T = {T 0} ∪ Set.range (Fin.tail T) := by
    conv_lhs => rw [← Fin.cons_self_tail T]
    rw [Fin.range_cons, Set.insert_eq]
  show K ⊔ adjoin k (Set.range T) = K ⊔ adjoin k (Set.range (Fin.tail T)) ⊔ adjoin k {T 0}
  rw [hr, adjoin_union, sup_comm (adjoin k {T 0}), ← sup_assoc]

theorem adjoinTuple_zero (K : IntermediateField k (Ω)) (T : Fin 0 → Ω) : adjoinTuple K T = K := by
  show K ⊔ adjoin k (Set.range T) = K
  rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]

theorem trdeg_adjoinTuple_and_rank_add_residueTrdeg_of_isGaussTuple [Desingularization.PerfectBaseField k] [IsAlgClosed (Ω)]
    (hw : ImmediateExtensions.IsTrivialOnBase k (Ω) (normValuation (Ω)))
    (K₀ : IntermediateField k (Ω)) (hK₀ : Algebra.EssFiniteType k K₀) :
    ∀ (n : ℕ) (T : Fin n → Ω), IsGaussTuple (normValuation (Ω)) K₀.val T (fun i => ‖T i‖₊) → (∀ i, T i ≠ 0) →
      Algebra.trdeg k (adjoinTuple K₀ T) = Algebra.trdeg k K₀ + n ∧
      Desingularization.rationalRank (Desingularization.restrict (normValuation (Ω)) (adjoinTuple K₀ T)) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation (Ω)) (adjoinTuple K₀ T)) =
        Desingularization.rationalRank (Desingularization.restrict (normValuation (Ω)) K₀) + Desingularization.residueTrdeg k (Desingularization.restrict (normValuation (Ω)) K₀) + n := by
  intro n
  induction n with
  | zero =>
    intro T _ _
    rw [adjoinTuple_zero]
    simp
  | succ n ih =>
    intro T hG hT0
    obtain ⟨ih1, ih2⟩ := ih (Fin.tail T) (MonomialChartAdjoinGauss.isGaussTuple_tail hG) (fun i => hT0 i.succ)
    have hE : Algebra.EssFiniteType k (adjoinTuple K₀ (Fin.tail T)) :=
      essFiniteType_sup_adjoin_of_finite hK₀ (Set.range (Fin.tail T)) (Set.finite_range _)
    have hr0 : (fun i => ‖T i‖₊) 0 ≠ 0 := by simpa using hT0 0
    have hg : Desingularization.SemistableReduction.LocalMonomialization.IsGaussVariable (normValuation (Ω)) (adjoinTuple K₀ (Fin.tail T)) (T 0) :=
      MonomialChartAdjoinGauss.isGaussVariable_head_of_ne_zero hG hr0
    obtain ⟨htr, hA, hB⟩ := Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw (adjoinTuple K₀ (Fin.tail T)) (T 0) hE hg
    rw [adjoinTuple_succ]
    refine ⟨?_, ?_⟩
    · rw [trdeg_sup_adjoin_of_transcendental htr, ih1, Nat.cast_succ, add_assoc]
    · by_cases hc : ∃ m : ℕ, 0 < m ∧ ∃ h ∈ adjoinTuple K₀ (Fin.tail T), normValuation (Ω) (T 0) ^ m = normValuation (Ω) h
      · obtain ⟨h1, h2⟩ := hB hc
        rw [h1, h2]; omega
      · obtain ⟨h1, h2⟩ := hA (fun m hm h hh he => hc ⟨m, hm, h, hh, he⟩)
        rw [h1, h2]; omega

end Desingularization.SemistableReduction.EquivariantActions.MonomialRefinement
