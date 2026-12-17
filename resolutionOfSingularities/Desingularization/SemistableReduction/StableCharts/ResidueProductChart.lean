import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.GaussProductChart
import Desingularization.SemistableReduction.StableCharts.GaussExtensionCriteria
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBasePointLifting
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras
namespace GaussTupleResidueChart
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monomialChart_hasResidueCoords_of_eq {K₁ K₂ : IntermediateField k Ω} (h : K₁ = K₂) (D : MonomialChart w K₁) :
    ∃ D' : MonomialChart w K₂, D'.R = D.R ∧ D'.HasParameters D.x D.y ∧ D'.HasResidueCoords D.W := by
  subst h
  exact ⟨D, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, rfl, fun l => rfl⟩

theorem exists_chart_adjoin_isGaussVariable_snoc (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussExtensionRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTransOrHasMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w) {L : IntermediateField k Ω}
    (D : MonomialChart w L) {z : Ω} (hz : IsGaussVariable w L z) (hz1 : w z = 1) :
    ∃ D' : MonomialChart w (L ⊔ k⟮z⟯), D'.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {z}) ∧ D'.HasParameters D.x D.y ∧
      D'.HasResidueCoords (Fin.snoc (α := fun _ => Ω) D.W z) := by
  obtain ⟨htr, -, hrs⟩ := hGaussExtensionRatRankResTrdeg L z (MonomialChart.essFiniteType D) hz
  obtain ⟨hr, hs⟩ := hrs ⟨1, one_pos, 1, L.one_mem, by rw [pow_one, hz1, map_one]⟩
  have hres : Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) D.W z) := by
    rcases hResTransOrHasMinpoly L D z hz1.le with h | ⟨h, hmon, hcoef, hlt, -⟩
    · exact h.1
    · exfalso
      have := hz.2 h (fun i => D.mem_field_of_mem_localRing (hcoef i)) h.natDegree
      rw [hmon.coeff_natDegree, map_one, one_mul, hz1, one_pow] at this
      exact absurd hlt (not_lt.2 this)
  set R' := localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {z}) with hR'
  have hCR : D.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  obtain ⟨D', hD'R, hD'xy, hD'W⟩ := hX L (L ⊔ k⟮z⟯) D ∅ z D.r D.c D.x D.y R' (by simp) (by simp [hR'])
    (by simp) (fun i => ⟨hCR (D.x_mem i).1, (D.x_mem i).2⟩) (fun j => ⟨hCR (D.y_mem j).1, (D.y_mem j).2⟩)
    (by simp) (fun i => MemIdealSpan.self (z := Sum.elim D.x D.y) i) hres D.valIndep (D.r_eq.trans hr.symm)
    (by rw [D.s_eq, hs])
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← D.dim_eq]; push_cast; ring)
  exact ⟨D', hD'R, hD'xy, hD'W⟩

def optionSumEquiv (α : Type) (N : ℕ) : Option (α ⊕ Fin N) ≃ α ⊕ Fin (N + 1) where
  toFun := fun o => match o with
    | none => Sum.inr 0
    | some (Sum.inl x) => Sum.inl x
    | some (Sum.inr i) => Sum.inr i.succ
  invFun := fun s => match s with
    | Sum.inl x => some (Sum.inl x)
    | Sum.inr i => Fin.cases none (fun j => some (Sum.inr j)) i
  left_inv := by
    intro o; rcases o with _ | (x | i) <;> simp
  right_inv := by
    intro s; rcases s with x | i
    · rfl
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem exists_equiv_snoc_eq_sumElim {s₁ cs N : ℕ} {W₁ : Fin s₁ → Ω} {CW : Fin cs → Ω} {a : Fin (N + 1) → Ω}
    (e₁ : Fin s₁ ≃ Fin cs ⊕ Fin N) (he₁ : ∀ l, W₁ l = Sum.elim CW (Fin.tail a) (e₁ l)) :
    ∃ e : Fin (s₁ + 1) ≃ Fin cs ⊕ Fin (N + 1),
      ∀ m, Fin.snoc (α := fun _ => Ω) W₁ (a 0) m = Sum.elim CW a (e m) := by
  refine ⟨(finSuccEquiv' (Fin.last s₁)).trans (e₁.optionCongr.trans (optionSumEquiv _ N)), fun m => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) m
  · simp [finSuccEquiv'_at, optionSumEquiv]
  · rw [Fin.snoc_castSucc, he₁ j]
    simp only [Equiv.trans_apply, finSuccEquiv'_last_apply_castSucc, Equiv.optionCongr_apply, Option.map_some]
    rcases e₁ j with x | i <;> simp [optionSumEquiv, Fin.tail]

end GaussTupleResidueChart

namespace GaussTupleResidueChart
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_chart_adjoin_isGaussTuple_residueCoords (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussExtensionRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTransOrHasMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w)
    (K : IntermediateField k Ω) (C : MonomialChart w K) : ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : MonomialChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
      D.HasParameters C.x C.y ∧ ∃ e : Fin D.s ≃ Fin C.s ⊕ Fin N, ∀ l, D.W l = Sum.elim C.W a (e l) := by
  intro N
  induction N with
  | zero =>
    intro a _
    have hK : K = K ⊔ adjoin k (Set.range a) := by simp
    obtain ⟨D, hDR, hDxy, hs, hW⟩ := exists_monomialChart_hasResidueCoords_of_eq hK C
    refine ⟨D, ?_, hDxy, (finCongr hs).trans (Equiv.sumEmpty _ _).symm, fun l => ?_⟩
    · rw [hDR, Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq, C.localizationAtCenterSubalgebra_localRing]
    · rw [hW l]; rfl
  | succ N ih =>
    intro a hG
    obtain ⟨D₁, hD₁R, hD₁xy, e₁, he₁⟩ := ih (Fin.tail a) (GaussVariableChart.isGaussTuple_tail hG)
    obtain ⟨D₂, hD₂R, hD₂xy, hs₂, hW₂⟩ := exists_chart_adjoin_isGaussVariable_snoc hX hGaussExtensionRatRankResTrdeg hResTransOrHasMinpoly D₁ (GaussVariableChart.isGaussVariable_head hG) (hG.1 0)
    have hrange : Set.range a = insert (a 0) (Set.range (Fin.tail a)) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hF : (K ⊔ adjoin k (Set.range (Fin.tail a))) ⊔ k⟮a 0⟯ = K ⊔ adjoin k (Set.range a) := by
      rw [hrange, sup_assoc]; congr 1
      rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]
    obtain ⟨D, hDR, hDxy, hs, hW⟩ := exists_monomialChart_hasResidueCoords_of_eq hF D₂
    obtain ⟨e₂, he₂⟩ := exists_equiv_snoc_eq_sumElim (a := a) e₁ he₁
    refine ⟨D, ?_, Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement.hasParameters_trans hDxy (Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement.hasParameters_trans hD₂xy hD₁xy),
      (finCongr (hs.trans hs₂)).trans e₂, fun l => ?_⟩
    · rw [hDR, hD₂R, hD₁R, localizationAtCenterSubalgebra_sup_left, sup_assoc, ← Algebra.adjoin_union, hrange, Set.union_comm,
        ← Set.insert_eq]
    · rw [hW l, hW₂, he₂]; rfl

end GaussTupleResidueChart

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsProductChart [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) : ExistsProductChart k Ω := fun K C N a hG =>
  GaussTupleResidueChart.exists_chart_adjoin_isGaussTuple_residueCoords (Desingularization.SemistableReduction.Charts.TrivialOnBase.chartExtendsTranscendentalResidue_of_isTrivialOnBase hw) (Desingularization.SemistableReduction.Charts.TrivialOnBase.gaussExtensionRatRankResTrdeg_of_isTrivialOnBase hw) (Desingularization.SemistableReduction.Charts.TrivialOnBase.residueTranscendentalOrHasMinpoly_of_isTrivialOnBase hw) K C N a hG

end Desingularization.SemistableReduction.FormalFlows
