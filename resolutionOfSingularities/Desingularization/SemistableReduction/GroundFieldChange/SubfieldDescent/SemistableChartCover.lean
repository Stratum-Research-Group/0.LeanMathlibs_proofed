import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.ChartCover
import Desingularization.SemistableReduction.GroundFieldChange.SubfieldDescent.SubfieldDescent

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def ExistsFiniteCoverBySemistableOrHorizontalCharts : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ∀ (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K) (A : Subalgebra g.vE.integer K),
      IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm L A →
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsVertical g R → IsSemistableForm L (L.restrictSubalgebra R)) →
      (∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
      ∃ t : Set (Subalgebra g.vE.integer K), t.Finite ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = (⋃ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') ∧
        ∀ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm L A' ∧ (IsSemistableLogChartAt L (L.restrictSubalgebra A') ∨ IsGenericFiberChartAt L (L.restrictSubalgebra A'))

theorem exists_cover_of_chartCover (h : ExistsFiniteCoverBySemistableOrHorizontalCharts.{u}) : SemistableReductionOverBaseSubfield.{u} := by
  intro kk _ _ _ g _ rft hK h' K _ _ X hF hV hh L₁
  obtain ⟨L₀, L, 𝔱, hle, hlev, h𝔱, hl, hhor, hver⟩ := hK h' K X hF hV hh L₁
  refine ⟨L₀, L, 𝔱, hle, hlev, h𝔱, fun i => ⟨(hl i).1, (hl i).2.1, ?_⟩⟩
  obtain ⟨s, hs, hA, hcov⟩ := (hl i).2.2
  have key : ∀ A ∈ s, ∃ t : Set (Subalgebra g.vE.integer (K i)), t.Finite ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = (⋃ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A') ∧
      ∀ A' ∈ t, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A' ∧ IsChartDefinedOverForm (L i) A' ∧
        (IsSemistableLogChartAt (L i) ((L i).restrictSubalgebra A') ∨ IsGenericFiberChartAt (L i) ((L i).restrictSubalgebra A')) := by
    intro A hAs
    have mem : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, R ∈ ⋃ B ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec B :=
      fun R hR => Set.mem_biUnion hAs hR
    exact h kk g rft (K i) (L i) A (hF i) (hA A hAs).1 (hA A hAs).2
      (fun R hR hv => (hver i R (by rw [hcov]; exact mem R hR) hv).2)
      (fun R hR hv => hhor i R (by rw [hcov]; exact mem R hR) hv)
  choose! t ht1 ht2 ht3 using key
  refine ⟨⋃ A ∈ s, t A, hs.biUnion ht1, ?_, ?_⟩
  · rw [hcov]
    ext R
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨A, hAs, hR⟩
      rw [ht2 A hAs] at hR
      simp only [Set.mem_iUnion] at hR
      obtain ⟨A', hA', hR'⟩ := hR
      exact ⟨A', ⟨A, hAs, hA'⟩, hR'⟩
    · rintro ⟨A', ⟨A, hAs, hA'⟩, hR'⟩
      refine ⟨A, hAs, ?_⟩
      rw [ht2 A hAs]
      exact Set.mem_biUnion hA' hR'
  · intro A' hA'
    simp only [Set.mem_iUnion] at hA'
    obtain ⟨A, hAs, hA''⟩ := hA'
    exact ht3 A hAs A' hA''

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
