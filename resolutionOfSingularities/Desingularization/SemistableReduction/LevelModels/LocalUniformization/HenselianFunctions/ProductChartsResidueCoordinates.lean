import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.StabilityProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ProductChartReduction
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldNearPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
namespace ProductChartResidueCoordinates
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_chart_of_eq_hasResidueCoordinates {K₁ K₂ : IntermediateField k Ω} (h : K₁ = K₂) (D : ValuationChart w K₁) :
    ∃ D' : ValuationChart w K₂, D'.R = D.R ∧ D'.HasParameters D.x D.y ∧ D'.HasResidueCoordinates D.W ∧ D'.HasPiAndComplementaryParameter D.π D.x0 := by
  subst h
  exact ⟨D, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, ⟨rfl, fun l => rfl⟩, rfl, rfl⟩

theorem exists_chart_sup_adjoin_snoc_residueCoord (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdegGaussExt : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscendentalOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) {L : IntermediateField k Ω}
    (D : ValuationChart w L) {z : Ω} (hz : IsGaussVariable w L z) (hz1 : w z = 1) :
    ∃ D' : ValuationChart w (L ⊔ k⟮z⟯), D'.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {z}) ∧ D'.HasParameters D.x D.y ∧
      D'.HasResidueCoordinates (Fin.snoc (α := fun _ => Ω) D.W z) ∧ D'.HasPiAndComplementaryParameter D.π D.x0 := by
  obtain ⟨htr, -, hrs⟩ := hRatRankResTrdegGaussExt L z (ValuationChart.essFiniteType D) hz
  obtain ⟨hr, hs⟩ := hrs ⟨1, one_pos, 1, L.one_mem, by rw [pow_one, hz1, map_one]⟩
  have hres : ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) D.W z) := by
    rcases hResTranscendentalOrMinpoly L D z hz1.le with h | ⟨h, hmon, hcoef, hlt, -⟩
    · exact h.1
    · exfalso
      have := hz.2 h (fun i => D.mem_field_of_mem_ring (hcoef i)) h.natDegree
      rw [hmon.coeff_natDegree, map_one, one_mul, hz1, one_pow] at this
      exact absurd hlt (not_lt.2 this)
  set R' := localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {z}) with hR'
  have hCR : D.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  obtain ⟨D', hD'R, hD'xy, hD'W, hD'π⟩ := hX L (L ⊔ k⟮z⟯) D ∅ z D.r D.c D.π D.x0 D.x D.y R' (by simp)
    (by simp [hR']) (by simp) D.pi_ne D.pi_lt D.prod_eq ⟨hCR D.x0_mem.1, D.x0_mem.2⟩
    (fun i => ⟨hCR (D.x_mem i).1, (D.x_mem i).2⟩) (fun j => ⟨hCR (D.y_mem j).1, (D.y_mem j).2⟩)
    (by simp) (fun i => MemIdealSpanSupMaximalIdealOfBase.generator (z := maxIdealGenerators D.x0 D.x D.y) i) hres D.valIndep (D.r_eq.trans hr.symm)
    (by rw [D.s_eq, hs])
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← D.dim_eq]; push_cast; ring)
  exact ⟨D', hD'R, hD'xy, hD'W, hD'π⟩

def optionSumEquivSumFinSucc (α : Type) (N : ℕ) : Option (α ⊕ Fin N) ≃ α ⊕ Fin (N + 1) where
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
  refine ⟨(finSuccEquiv' (Fin.last s₁)).trans (e₁.optionCongr.trans (optionSumEquivSumFinSucc _ N)), fun m => ?_⟩
  refine Fin.lastCases ?_ (fun j => ?_) m
  · simp [finSuccEquiv'_at, optionSumEquivSumFinSucc]
  · rw [Fin.snoc_castSucc, he₁ j]
    simp only [Equiv.trans_apply, finSuccEquiv'_last_apply_castSucc, Equiv.optionCongr_apply, Option.map_some]
    rcases e₁ j with x | i <;> simp [optionSumEquivSumFinSucc, Fin.tail]

end ProductChartResidueCoordinates

namespace ProductChartResidueCoordinates
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_productChart_residueCoord_of_isGaussTuple (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdegGaussExt : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscendentalOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w)
    (K : IntermediateField k Ω) (C : ValuationChart w K) : ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : ValuationChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) ∧
      D.HasParameters C.x C.y ∧ D.HasPiAndComplementaryParameter C.π C.x0 ∧ ∃ e : Fin D.s ≃ Fin C.s ⊕ Fin N, ∀ l, D.W l = Sum.elim C.W a (e l) := by
  intro N
  induction N with
  | zero =>
    intro a _
    have hK : K = K ⊔ adjoin k (Set.range a) := by simp
    obtain ⟨D, hDR, hDxy, ⟨hs, hW⟩, hDπ⟩ := exists_chart_of_eq_hasResidueCoordinates hK C
    refine ⟨D, ?_, hDxy, hDπ, (finCongr hs).trans (Equiv.sumEmpty _ _).symm, fun l => ?_⟩
    · rw [hDR, Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq, C.centerSubalgebra_ring]
    · rw [hW l]; rfl
  | succ N ih =>
    intro a hG
    obtain ⟨D₁, hD₁R, hD₁xy, hD₁π, e₁, he₁⟩ := ih (Fin.tail a) (ProductChartOfGaussTuple.isGaussTuple_tail hG)
    obtain ⟨D₂, hD₂R, hD₂xy, ⟨hs₂, hW₂⟩, hD₂π⟩ :=
      exists_chart_sup_adjoin_snoc_residueCoord hX hRatRankResTrdegGaussExt hResTranscendentalOrMinpoly D₁ (ProductChartOfGaussTuple.isGaussVariable_head hG) (hG.1 0)
    have hrange : Set.range a = insert (a 0) (Set.range (Fin.tail a)) := by
      ext z; constructor
      · rintro ⟨i, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hF : (K ⊔ adjoin k (Set.range (Fin.tail a))) ⊔ k⟮a 0⟯ = K ⊔ adjoin k (Set.range a) := by
      rw [hrange, sup_assoc]; congr 1
      rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]
    obtain ⟨D, hDR, hDxy, ⟨hs, hW⟩, hDπ⟩ := exists_chart_of_eq_hasResidueCoordinates hF D₂
    obtain ⟨e₂, he₂⟩ := exists_equiv_snoc_eq_sumElim (a := a) e₁ he₁
    refine ⟨D, ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.hasParameters_trans hDxy (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.hasParameters_trans hD₂xy hD₁xy),
      ⟨hDπ.1.trans (hD₂π.1.trans hD₁π.1), hDπ.2.trans (hD₂π.2.trans hD₁π.2)⟩,
      (finCongr (hs.trans hs₂)).trans e₂, fun l => ?_⟩
    · rw [hDR, hD₂R, hD₁R, centerSubalgebra_sup_centerSubalgebra, sup_assoc, ← Algebra.adjoin_union, hrange, Set.union_comm,
        ← Set.insert_eq]
    · rw [hW l, hW₂, he₂]; rfl

end ProductChartResidueCoordinates

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsProductChartSamePi [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ExistsProductChartSamePi k Ω := fun K C N a hG =>
  ProductChartResidueCoordinates.exists_productChart_residueCoord_of_isGaussTuple Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.chartExtendsTranscendentalResidue (Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.ratRankResTrdegOfGaussExtension_of_isGround hg) Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.residueTranscendentalOrMinpoly K C N a hG

theorem existsProductChart [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
    (hg : Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.GroundFields.IsGround k Ω (normValuation Ω)) : ExistsProductChart k Ω :=
  existsProductChart_of_existsProductChartSamePi (existsProductChartSamePi hg)

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
