import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
import Mathlib
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

def ChartFormOverDiscreteSubfieldOfSemistableReduction : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupForm g → SemistableReductionChartForm g g.E₀

def SemistableChartDataDescendsToCommonSubfield : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (𝔱 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)) (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i))
      (F₁ : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (X i) (𝔱 i)) → (∀ i, (L i).toDiscreteSubfieldOver = L₀) → (∀ i, FormLE (F₁ i) (L i)) →
      (∀ i, SemistableChartData (L i) (X i) (𝔱 i)) →
      ∃ (F₀' : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₁ i ≤ F i) ∧ (∀ i, (F i).toDiscreteSubfieldOver = F₀') ∧
        ∀ i, SemistableChartData (F i) (X i) (𝔱 i)

def NormalizedBlowupCommutesWithFormDescent : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ∀ (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
      (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X 𝔱 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱) →
      IsCoveredByFormCharts M X → IdealHasFormOnCharts M X 𝔱 → IsCoveredByFormCharts M (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱) →
      ∃ (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf M.valuation M.FormField) (N : ℕ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (M.formSpace X) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (M.formSpace X) 𝔰 ∧
        (∀ n, N ≤ n → ∀ S ∈ M.formSpace X, M.uniformizerForm ^ n ∈ 𝔰 S) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (M.formSpace X) 𝔰) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (M.formSpace X) 𝔰 = M.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱)

def ChartFormOverBaseSubfieldOfDiscreteSubfield : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → SemistableReductionChartForm g g.E₀ → SemistableReductionChartForm g g.F₀

def SemistableReductionOfChartFormOverBaseSubfield : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] (g : RankOneBase kk),
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → SemistableReductionChartForm g g.F₀ → ExistsRegularSemistableBlowupOverFracField g

theorem chartFormOverBaseSubfield_of_levelLift_of_chartDescent (h1 : ExistsLevelFormAboveSmallForm.{u}) (h2 : SemistableChartDataDescendsToCommonSubfield.{u}) : ChartFormOverBaseSubfieldOfDiscreteSubfield.{u} := by
  intro p _ kk _ _ _ g rft hK h K _ _ X hF hV hh F₁
  choose L₁ hL₁ using fun i => h1 kk g (K i) (F₁ i)
  obtain ⟨L₀, L, 𝔱, hle, hlev, h𝔱, hd⟩ := hK h K X hF hV hh L₁
  obtain ⟨F₀', F, hF₁, hFl, hFd⟩ := h2 p kk g rft h K X 𝔱 L₀ L F₁ hF hV (fun i => (h𝔱 i).1) hlev
    (fun i => (hL₁ i).mono_right (hle i)) hd
  exact ⟨F₀', F, 𝔱, hF₁, hFl, h𝔱, hFd⟩

theorem semistableReductionOfChartForm_of_descent_of_regular (h1 : NormalizedBlowupCommutesWithFormDescent.{u}) (h2 : ChartSpecDescends.{u}) (h3 : RegularSemistableOfSemistableLogChart.{u}) (h4 : RegularOfGenericFiberChart.{u}) : SemistableReductionOfChartFormOverBaseSubfield.{u} := by
  intro p _ kk _ _ _ g rft hK h K _ _ X hF hV hh F₁
  obtain ⟨F₀', F, 𝔱, hle, hlev, h𝔱, hd⟩ := hK h K X hF hV hh F₁
  choose 𝔰 N hv hI hN hnv hn using fun i => h1 p kk g rft g.F₀ (K i) (F i) (X i) (𝔱 i) (hF i) (hV i) (h𝔱 i).1 (h𝔱 i).2.1
    (h𝔱 i).2.2 (hd i).1 (hd i).2.1 (hd i).2.2.isCoveredByFormCharts
  refine ⟨F₀', F, 𝔰, Finset.univ.sup N, hle, hlev, fun i => ⟨(hd i).1, hv i, hI i⟩,
    fun i S hS => hN i _ (Finset.le_sup (Finset.mem_univ i)) S hS, hnv, fun i S hS => ?_⟩
  rw [hn i] at hS
  obtain ⟨R, hR, rfl⟩ := hS
  obtain ⟨s, -, hcov, hA⟩ := (hd i).2.2
  rw [hcov] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hAs, hRA⟩ := hR
  obtain ⟨hch, hlv, hc⟩ := hA A hAs
  have hmem : (F i).restrictSubalgebra R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec ((F i).restrictSubalgebra A) := by
    rw [← (h2 kk g g.F₀ (K i) (F i) A hch hlv).2]; exact ⟨R, hRA, rfl⟩
  rcases hc with ⟨r, c, d, e, y, W, hlog⟩ | ⟨c, d, y, W, hlog⟩
  · exact h3 (F i).E (F i).valuation rfl (F i).FormField (F i).uniformizerIdeal _ r c d e y W hlog _ hmem
  · obtain ⟨hreg, hu⟩ := h4 (F i).E (F i).valuation (F i).FormField (F i).uniformizerIdeal _ c d y W hlog _ hmem
    have hpi : (F i).subfieldUniformizer ≠ 0 := fun h0 => (F i).ne (congrArg Subtype.val h0)
    exact ⟨hreg, (hu _ hpi).1, fun hnon => absurd (hu _ hpi) hnon.2⟩

theorem semistableBlowupDescendsToFracField_of_chartDescents (h0 : ChartFormOverDiscreteSubfieldOfSemistableReduction.{u}) (h1 : ExistsLevelFormAboveSmallForm.{u}) (h2 : SemistableChartDataDescendsToCommonSubfield.{u}) (h3 : NormalizedBlowupCommutesWithFormDescent.{u}) (h4 : ChartSpecDescends.{u})
    (h5 : RegularSemistableOfSemistableLogChart.{u}) (h6 : RegularOfGenericFiberChart.{u}) : SemistableBlowupDescendsToFracField.{u} :=
  fun p _ kk _ _ _ g rft hK => semistableReductionOfChartForm_of_descent_of_regular h3 h4 h5 h6 p kk g rft (chartFormOverBaseSubfield_of_levelLift_of_chartDescent h1 h2 p kk g rft (h0 p kk g rft hK))

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
