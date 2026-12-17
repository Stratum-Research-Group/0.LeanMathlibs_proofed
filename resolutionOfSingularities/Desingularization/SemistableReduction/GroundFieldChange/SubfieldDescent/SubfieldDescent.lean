import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
import Desingularization.SemistableReduction.GroundFieldChange.SemistableRefinement.GoodModelRefinement

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

def SemistableReductionOverBaseSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ExistsSemistableBlowupForm g → SemistableReductionChartForm g g.E₀

def ExistsCommonLevelSemistableDataOfFiniteFamily : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE →
    ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
      (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)) (𝔱 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)) (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i))
      (F₁ : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (X i) (𝔱 i)) → (∀ i, (L i).toDiscreteSubfieldOver = L₀) → (∀ i, FormLE (F₁ i) (L i)) →
      (∀ i, SemistableChartData (L i) (X i) (𝔱 i)) →
      ∃ (F₀' : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)), (∀ i, F₁ i ≤ F i) ∧ (∀ i, (F i).toDiscreteSubfieldOver = F₀') ∧
        ∀ i, SemistableChartData (F i) (X i) (𝔱 i)

def BlowupCommutesWithDescentToSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → ∀ (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
      (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X 𝔱 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱) →
      IsCoveredByFormCharts M X → IdealHasFormOnCharts M X 𝔱 → IsCoveredByFormCharts M (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱) →
      ∃ (𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf M.valuation M.FormField) (N : ℕ), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (M.formSpace X) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (M.formSpace X) 𝔰 ∧
        (∀ n, N ≤ n → ∀ S ∈ M.formSpace X, M.uniformizerForm ^ n ∈ 𝔰 S) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (M.formSpace X) 𝔰) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (M.formSpace X) 𝔰 = M.formSpace (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱)

def SemistableReductionDescendsToSmallerSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb],
    Desingularization.SemistableReduction.LevelSubrings.NormalizationIsFG g.vE → SemistableReductionChartForm g g.E₀ → SemistableReductionChartForm g g.F₀

theorem smallness_of_lift_of_familyDescent (h1 : ExistsLevelFormAboveSmallForm.{u}) (h2 : ExistsCommonLevelSemistableDataOfFiniteFamily.{u}) : SemistableReductionDescendsToSmallerSubfield.{u} := by
  intro kk _ _ _ g _ rft hK h K _ _ X hF hV hh F₁
  choose L₁ hL₁ using fun i => h1 kk g (K i) (F₁ i)
  obtain ⟨L₀, L, 𝔱, hle, hlev, h𝔱, hd⟩ := hK h K X hF hV hh L₁
  obtain ⟨F₀', F, hF₁, hFl, hFd⟩ := h2 kk g rft h K X 𝔱 L₀ L F₁ hF hV (fun i => (h𝔱 i).1) hlev
    (fun i => (hL₁ i).mono_right (hle i)) hd
  exact ⟨F₀', F, 𝔱, hF₁, hFl, h𝔱, hFd⟩

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
