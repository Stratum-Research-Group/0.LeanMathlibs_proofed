import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussTupleSplitByCoeff
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.ValuationLeOneSubalgebra Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.AdjoinedChartRings
namespace ProductChartOfGaussTuple
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_chart_of_eq {K₁ K₂ : IntermediateField k Ω} (h : K₁ = K₂) (D : ValuationChart w K₁) :
    ∃ D' : ValuationChart w K₂, D'.R = D.R ∧ D'.HasParameters D.x D.y ∧ D'.HasPiAndComplementaryParameter D.π D.x0 := by
  subst h
  exact ⟨D, rfl, ⟨rfl, rfl, fun i => rfl, fun j => rfl⟩, rfl, rfl⟩

theorem exists_chart_sup_adjoin_of_isGaussVariable (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdeg : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) {L : IntermediateField k Ω}
    (D : ValuationChart w L) {z : Ω} (hz : IsGaussVariable w L z) (hz1 : w z = 1) :
    ∃ D' : ValuationChart w (L ⊔ k⟮z⟯), D'.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {z}) ∧ D'.HasParameters D.x D.y ∧
      D'.HasPiAndComplementaryParameter D.π D.x0 := by
  obtain ⟨htr, -, hrs⟩ := hRatRankResTrdeg L z (ValuationChart.essFiniteType D) hz
  obtain ⟨hr, hs⟩ := hrs ⟨1, one_pos, 1, L.one_mem, by rw [pow_one, hz1, map_one]⟩
  have hres : ResiduesAlgebraicIndependent k w (Fin.snoc (α := fun _ => Ω) D.W z) := by
    rcases hResTranscOrMinpoly L D z hz1.le with h | ⟨h, hmon, hcoef, hlt, -⟩
    · exact h.1
    · exfalso
      have := hz.2 h (fun i => D.mem_field_of_mem_ring (hcoef i)) h.natDegree
      rw [hmon.coeff_natDegree, map_one, one_mul, hz1, one_pow] at this
      exact absurd hlt (not_lt.2 this)
  set R' := localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) {z}) with hR'
  have hCR : D.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  obtain ⟨D', hD'R, hD'xy, -, hD'π⟩ := hX L (L ⊔ k⟮z⟯) D ∅ z D.r D.c D.π D.x0 D.x D.y R' (by simp) (by simp [hR'])
    (by simp) D.pi_ne D.pi_lt D.prod_eq ⟨hCR D.x0_mem.1, D.x0_mem.2⟩
    (fun i => ⟨hCR (D.x_mem i).1, (D.x_mem i).2⟩) (fun j => ⟨hCR (D.y_mem j).1, (D.y_mem j).2⟩)
    (by simp) (fun i => MemIdealSpanSupMaximalIdealOfBase.generator (R := R') (z := maxIdealGenerators D.x0 D.x D.y) i) hres D.valIndep (D.r_eq.trans hr.symm)
    (by rw [D.s_eq, hs])
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← D.dim_eq]; push_cast; ring)
  exact ⟨D', hD'R, hD'xy, hD'π⟩

theorem exists_productChart_of_isGaussTuple (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdeg : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w)
    (K : IntermediateField k Ω) (C : ValuationChart w K) : ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : ValuationChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k w) (Set.range a)) ∧
      D.HasParameters C.x C.y ∧ D.HasPiAndComplementaryParameter C.π C.x0 := by
  intro N
  induction N with
  | zero =>
    intro a _
    have hK : K = K ⊔ adjoin k (Set.range a) := by simp
    obtain ⟨D, hDR, hDxy, hDπ⟩ := exists_chart_of_eq hK C
    refine ⟨D, ?_, hDxy, hDπ⟩
    rw [hDR, Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq, C.centerSubalgebra_ring]
  | succ N ih =>
    intro a hG
    obtain ⟨D₁, hD₁R, hD₁xy, hD₁π⟩ := ih (Fin.tail a) (isGaussTuple_tail hG)
    obtain ⟨D₂, hD₂R, hD₂xy, hD₂π⟩ := exists_chart_sup_adjoin_of_isGaussVariable hX hRatRankResTrdeg hResTranscOrMinpoly D₁ (isGaussVariable_head hG) (hG.1 0)
    have hrange : Set.range a = insert (a 0) (Set.range (Fin.tail a)) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        exact Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hF : (K ⊔ adjoin k (Set.range (Fin.tail a))) ⊔ k⟮a 0⟯ = K ⊔ adjoin k (Set.range a) := by
      rw [hrange, sup_assoc]
      congr 1
      rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]
    obtain ⟨D, hDR, hDxy, hDπ⟩ := exists_chart_of_eq hF D₂
    refine ⟨D, ?_, Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.hasParameters_trans hDxy (Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.HenselizationSubalgebra.hasParameters_trans hD₂xy hD₁xy),
      hDπ.1.trans (hD₂π.1.trans hD₁π.1), hDπ.2.trans (hD₂π.2.trans hD₁π.2)⟩
    rw [hDR, hD₂R, hD₁R, centerSubalgebra_sup_centerSubalgebra, sup_assoc, ← Algebra.adjoin_union, hrange, Set.union_comm,
      ← Set.insert_eq]

end ProductChartOfGaussTuple

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsProductChartOfGaussTuple (hX : ChartExtendsTranscendentalResidue k Ω w) (hRatRankResTrdeg : RatRankResTrdegOfGaussExtension k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrMinpoly k Ω w) :
    HenselizationSubalgebra.ExistsProductChartOfGaussTuple k Ω w := fun K C N a hG => ProductChartOfGaussTuple.exists_productChart_of_isGaussTuple hX hRatRankResTrdeg hResTranscOrMinpoly K C N a hG

end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
