import Desingularization.SemistableReduction.StableCharts.GaussTupleHeadTail
open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.LocalMonomialization.IntegerSubalgebra Desingularization.SemistableReduction.Charts Desingularization.SemistableReduction.Charts.AdjoinChartSubalgebras
namespace GaussVariableChart
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_monomialChart_of_eq {K₁ K₂ : IntermediateField k Ω} (h : K₁ = K₂) (D : MonomialChart w K₁) :
    ∃ D' : MonomialChart w K₂, D'.R = D.R ∧ D'.HasParameters D.x D.y := by
  subst h
  exact ⟨D, rfl, rfl, rfl, fun i => rfl, fun j => rfl⟩

theorem exists_chart_adjoin_isGaussVariable (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w) {L : IntermediateField k Ω}
    (D : MonomialChart w L) {z : Ω} (hz : IsGaussVariable w L z) (hz1 : w z = 1) :
    ∃ D' : MonomialChart w (L ⊔ k⟮z⟯), D'.R = localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {z}) ∧ D'.HasParameters D.x D.y := by
  obtain ⟨htr, -, hrs⟩ := hGaussRatRankResTrdeg L z (MonomialChart.essFiniteType D) hz
  obtain ⟨hr, hs⟩ := hrs ⟨1, one_pos, 1, L.one_mem, by rw [pow_one, hz1, map_one]⟩
  have hres : Desingularization.AlgebraicIndependentResidues k w (Fin.snoc (α := fun _ => Ω) D.W z) := by
    rcases hResTranscOrMinpoly L D z hz1.le with h | ⟨h, hmon, hcoef, hlt, -⟩
    · exact h.1
    · exfalso
      have := hz.2 h (fun i => D.mem_field_of_mem_localRing (hcoef i)) h.natDegree
      rw [hmon.coeff_natDegree, map_one, one_mul, hz1, one_pow] at this
      exact absurd hlt (not_lt.2 this)
  set R' := localizationAtCenterSubalgebra w (D.R ⊔ Algebra.adjoin k {z}) with hR'
  have hCR : D.R ≤ R' := le_sup_left.trans (le_localizationAtCenterSubalgebra _)
  obtain ⟨D', hD'R, hD'xy, -⟩ := hX L (L ⊔ k⟮z⟯) D ∅ z D.r D.c D.x D.y R' (by simp) (by simp [hR'])
    (by simp) (fun i => ⟨hCR (D.x_mem i).1, (D.x_mem i).2⟩) (fun j => ⟨hCR (D.y_mem j).1, (D.y_mem j).2⟩)
    (by simp) (fun i => MemIdealSpan.self (z := Sum.elim D.x D.y) i) hres D.valIndep (D.r_eq.trans hr.symm)
    (by rw [D.s_eq, hs])
    (by rw [trdeg_sup_adjoin_of_transcendental htr, ← D.dim_eq]; push_cast; ring)
  exact ⟨D', hD'R, hD'xy⟩

theorem exists_chart_adjoin_isGaussTuple (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w)
    (K : IntermediateField k Ω) (C : MonomialChart w K) : ∀ (N : ℕ) (a : Fin N → Ω), IsGaussTuple w K.val a 1 →
    ∃ D : MonomialChart w (K ⊔ adjoin k (Set.range a)), D.R = localizationAtCenterSubalgebra w (C.R ⊔ Algebra.adjoin k (Set.range a)) ∧
      D.HasParameters C.x C.y := by
  intro N
  induction N with
  | zero =>
    intro a _
    have hK : K = K ⊔ adjoin k (Set.range a) := by simp
    obtain ⟨D, hDR, hDxy⟩ := exists_monomialChart_of_eq hK C
    refine ⟨D, ?_, hDxy⟩
    rw [hDR, Set.range_eq_empty, Algebra.adjoin_empty, sup_bot_eq, C.localizationAtCenterSubalgebra_localRing]
  | succ N ih =>
    intro a hG
    obtain ⟨D₁, hD₁R, hD₁xy⟩ := ih (Fin.tail a) (isGaussTuple_tail hG)
    obtain ⟨D₂, hD₂R, hD₂xy⟩ := exists_chart_adjoin_isGaussVariable hX hGaussRatRankResTrdeg hResTranscOrMinpoly D₁ (isGaussVariable_head hG) (hG.1 0)
    have hrange : Set.range a = insert (a 0) (Set.range (Fin.tail a)) := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j, rfl⟩) i
      · rintro (rfl | ⟨j, rfl⟩)
        · exact ⟨0, rfl⟩
        · exact ⟨j.succ, rfl⟩
    have hF : (K ⊔ adjoin k (Set.range (Fin.tail a))) ⊔ k⟮a 0⟯ = K ⊔ adjoin k (Set.range a) := by
      rw [hrange, sup_assoc]
      congr 1
      rw [Set.insert_eq, IntermediateField.adjoin_union, sup_comm]
    obtain ⟨D, hDR, hDxy⟩ := exists_monomialChart_of_eq hF D₂
    refine ⟨D, ?_, Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement.hasParameters_trans hDxy (Desingularization.SemistableReduction.FormalFlows.LocalHenselizationToricRefinement.hasParameters_trans hD₂xy hD₁xy)⟩
    rw [hDR, hD₂R, hD₁R, localizationAtCenterSubalgebra_sup_left, sup_assoc, ← Algebra.adjoin_union, hrange, Set.union_comm,
      ← Set.insert_eq]

end GaussVariableChart

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem existsGaussProductChart (hX : ChartExtendsTranscendentalResidue k Ω w) (hGaussRatRankResTrdeg : GaussExtensionRatRankResTrdeg k Ω w) (hResTranscOrMinpoly : ResidueTranscendentalOrHasMinpoly k Ω w) :
    LocalHenselizationToricRefinement.ExistsGaussProductChart k Ω w := fun K C N a hG => GaussVariableChart.exists_chart_adjoin_isGaussTuple hX hGaussRatRankResTrdeg hResTranscOrMinpoly K C N a hG

end Desingularization.SemistableReduction.FormalFlows
