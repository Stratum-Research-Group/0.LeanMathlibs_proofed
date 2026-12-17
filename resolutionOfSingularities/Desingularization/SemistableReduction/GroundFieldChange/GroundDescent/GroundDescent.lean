import Desingularization.SemistableReduction.ResidueCharP.LogChartBlowups.SemistableLogCharts
import Desingularization.SemistableReduction.GroundFieldChange.SubfieldDescent.SubfieldDescent
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.NormalComponentDictionary

open AlgebraicGeometry CategoryTheory
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def GroundDescent : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupForm g → ExistsSemistableBlowupWithLogCharts g

theorem descent_of_cover_of_lift (h0 : SemistableReductionOverBaseSubfield.{u}) (h1 : ExistsLevelFormAboveSmallForm.{u}) (h2 : ExistsCommonLevelSemistableDataOfFiniteFamily.{u}) (h3 : BlowupCommutesWithDescentToSubfield.{u}) (h4 : ChartSpecDescends.{u})
    (h5 : RegularSemistableOfSemistableLogChart.{u}) (h6 : RegularOfGenericFiberChart.{u}) : GroundDescent.{u} := by
  intro kk _ _ _ g _ rft hK0 h K _ _ X hF hV hh F₁
  have hK : SemistableReductionChartForm g g.F₀ := smallness_of_lift_of_familyDescent h1 h2 kk g rft (h0 kk g rft hK0)
  obtain ⟨F₀', F, 𝔱, hle, hlev, h𝔱, hd⟩ := hK h K X hF hV hh F₁
  choose 𝔰 N hv hI hN hnv hn using fun i => h3 kk g rft g.F₀ (K i) (F i) (X i) (𝔱 i) (hF i) (hV i) (h𝔱 i).1 (h𝔱 i).2.1
    (h𝔱 i).2.2 (hd i).1 (hd i).2.1 (hd i).2.2.isCoveredByFormCharts
  have key : ∀ i, ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i),
      IsRegularAndSemistableAt (F i).uniformizerForm S ∧ ∃ A', IsSemistableLogChart (F i).valuation (F i).FormField A' ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := by
    intro i S hS
    rw [hn i] at hS
    obtain ⟨R, hR, rfl⟩ := hS
    obtain ⟨s, -, hcov, hA⟩ := (hd i).2.2
    rw [hcov] at hR
    simp only [Set.mem_iUnion] at hR
    obtain ⟨A, hAs, hRA⟩ := hR
    obtain ⟨hch, hlv, hc⟩ := hA A hAs
    have hmem : (F i).restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ((F i).restrictSubalgebra A) := by
      rw [← (h4 kk g g.F₀ (K i) (F i) A hch hlv).2]; exact ⟨R, hRA, rfl⟩
    rcases hc with ⟨r, c, d, e, y, W, hlog⟩ | ⟨c, d, y, W, hlog⟩
    · exact ⟨h5 (F i).E (F i).valuation rfl (F i).FormField (F i).uniformizerIdeal _ r c d e y W hlog _ hmem,
        _, Or.inl ⟨(F i).uniformizerIdeal, r, c, d, e, y, W, hlog⟩, hmem⟩
    · obtain ⟨hreg, hu⟩ := h6 (F i).E (F i).valuation (F i).FormField (F i).uniformizerIdeal _ c d y W hlog _ hmem
      have hpi : (F i).subfieldUniformizer ≠ 0 := fun h0 => (F i).ne (congrArg Subtype.val h0)
      exact ⟨⟨hreg, (hu _ hpi).1, fun hnon => absurd (hu _ hpi) hnon.2⟩, _, Or.inr ⟨(F i).uniformizerIdeal, c, d, y, W, hlog⟩, hmem⟩
  exact ⟨F₀', F, 𝔰, Finset.univ.sup N, hle, hlev, fun i => ⟨(hd i).1, hv i, hI i⟩,
    fun i S hS => hN i _ (Finset.le_sup (Finset.mem_univ i)) S hS, hnv, fun i S hS => (key i S hS).1, fun i S hS => (key i S hS).2⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
