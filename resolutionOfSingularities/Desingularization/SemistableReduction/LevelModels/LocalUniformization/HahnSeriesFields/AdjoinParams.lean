import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HahnSeriesFields.BoundaryResidueCoordinates
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByMonomial
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ParameterFamilies
noncomputable section

open Set IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord
open Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem adjoinParams_succ (K : IntermediateField k Ω) {n : ℕ} (T : Fin (n + 1) → Ω) :
    adjoinParams K T = adjoinParams K (Fin.tail T) ⊔ k⟮T 0⟯ := by
  have hr : Set.range T = {T 0} ∪ Set.range (Fin.tail T) := by
    conv_lhs => rw [← Fin.cons_self_tail T]
    rw [Fin.range_cons, Set.insert_eq]
  show K ⊔ adjoin k (Set.range T) = K ⊔ adjoin k (Set.range (Fin.tail T)) ⊔ adjoin k {T 0}
  rw [hr, adjoin_union, sup_comm (adjoin k {T 0}), ← sup_assoc]

theorem adjoinParams_zero (K : IntermediateField k Ω) (T : Fin 0 → Ω) : adjoinParams K T = K := by
  show K ⊔ adjoin k (Set.range T) = K
  rw [Set.range_eq_empty, adjoin_empty, sup_bot_eq]

theorem exists_chart_adjoinParams_of_isGaussTuple [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω]
    (hw : (∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) ∨ Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued ((normValuation Ω).comap (algebraMap k Ω)))
    (hA : AbhyankarInequality k Ω (normValuation Ω)) (hR : RatRankResTrdegOfGaussExtension k Ω (normValuation Ω)) (hP : PerronMultiplicative k Ω (normValuation Ω)) (hS : ChartExtendsSameResidue k Ω (normValuation Ω))
    (hT : ChartExtendsTranscendentalResidue k Ω (normValuation Ω)) (K₀ : IntermediateField k Ω) (C₀ : ValuationChart (normValuation Ω) K₀) :
    ∀ (n : ℕ) (T : Fin n → Ω) (r : Fin n → ℝ≥0), IsGaussTuple (normValuation Ω) K₀.val T r → (∀ i, r i ≠ 0) →
      ∃ C : ValuationChart (normValuation Ω) (adjoinParams K₀ T), adjoinBoundaryResidueCoord C₀ ≤ adjoinBoundaryResidueCoord C ∧ ∀ i, T i ∈ adjoinBoundaryResidueCoord C := by
  intro n
  induction n with
  | zero =>
    intro T r _ _
    rw [adjoinParams_zero]
    exact ⟨C₀, le_rfl, fun i => i.elim0⟩
  | succ n ih =>
    intro T r hG hr0
    obtain ⟨C₁, h1, h2⟩ := ih (Fin.tail T) (Fin.tail r) (MonomialChartOfGaussTuple.isGaussTuple_tail hG) (fun i => hr0 i.succ)
    have hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.IsGaussVariable (normValuation Ω) (adjoinParams K₀ (Fin.tail T)) (T 0) := MonomialChartOfGaussTuple.isGaussVariable_head_of_ne_zero hG (hr0 0)
    obtain ⟨C', h3, h4⟩ := exists_chart_sup_adjoin_of_isGaussVariable hw hA hR hP hS hT (adjoinParams K₀ (Fin.tail T)) C₁ (T 0) hg
    rw [adjoinParams_succ]
    refine ⟨C', h1.trans h3, fun i => ?_⟩
    induction i using Fin.cases with
    | zero => exact h4
    | succ j => exact h3 (h2 j)

theorem eq_of_mem_adjoin_of_eqOn {K : IntermediateField k Ω} {F : Type*} [Field F] [Algebra k F] (P Q : K →ₐ[k] F) {S : Set Ω}
    (hS : ∀ s ∈ S, ∃ hs : s ∈ K, Q ⟨s, hs⟩ = P ⟨s, hs⟩) {z : Ω} (hz : z ∈ adjoin k S) :
    ∃ hz : z ∈ K, Q ⟨z, hz⟩ = P ⟨z, hz⟩ := by
  let E : IntermediateField k Ω :=
    { carrier := {y | ∃ hy : y ∈ K, Q ⟨y, hy⟩ = P ⟨y, hy⟩}
      mul_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨mul_mem ha hb, by
        have : (⟨a * b, mul_mem ha hb⟩ : K) = ⟨a, ha⟩ * ⟨b, hb⟩ := rfl
        rw [this, map_mul, map_mul, ha', hb']⟩
      add_mem' := fun {a b} ⟨ha, ha'⟩ ⟨hb, hb'⟩ => ⟨add_mem ha hb, by
        have : (⟨a + b, add_mem ha hb⟩ : K) = ⟨a, ha⟩ + ⟨b, hb⟩ := rfl
        rw [this, map_add, map_add, ha', hb']⟩
      algebraMap_mem' := fun c => ⟨K.algebraMap_mem c, by
        have : (⟨algebraMap k Ω c, K.algebraMap_mem c⟩ : K) = algebraMap k K c := rfl
        rw [this, AlgHom.commutes, AlgHom.commutes]⟩
      inv_mem' := fun a ⟨ha, ha'⟩ => ⟨inv_mem ha, by
        have : (⟨a⁻¹, inv_mem ha⟩ : K) = (⟨a, ha⟩ : K)⁻¹ := rfl
        rw [this, map_inv₀, map_inv₀, ha']⟩ }
  exact (adjoin_le_iff.2 (fun s hs => hS s hs) : adjoin k S ≤ E) hz

end Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.BoundaryResidueCoord
