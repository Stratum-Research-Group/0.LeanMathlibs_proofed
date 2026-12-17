import Desingularization.SemistableReduction.ResidueCharP.ChartFormDescent.SemistableChartForm
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormsOverSubfield
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.NormalizedBlowupProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SpecLocalizationFromCoherence
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def CoherentAtEveryLevel : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints L.valuation

def IsLevelChartGeneratingIdeal {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (X : ModelSpace g.vE K) (𝔱 : IdealSheaf g.vE K) (A : Subalgebra g.vE.integer K) (T : Set M.FormField) : Prop :=
  Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOverForm M A ∧ spec A ⊆ X ∧ T.Finite ∧ T ⊆ (M.restrictSubalgebra A : Set M.FormField) ∧ ∀ R ∈ spec A, 𝔱 R = span R (M.incl '' T)

def IdealDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
    (X : ModelSpace g.vE K) (𝔱 : IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation → IsSeparatedVariety X → IsCoherentIdealSheaf X 𝔱 →
    IsCosupportedIn X 𝔱 (groundConstantIdealOnBase g K) → IsCoveredByFormCharts M X → IdealHasFormOnCharts M X 𝔱 →
    ∃ (𝔰 : IdealSheaf M.valuation M.FormField) (N : ℕ), IsCoherentIdealSheaf (M.formSpace X) 𝔰 ∧ (∀ n, N ≤ n → ∀ S ∈ M.formSpace X, M.uniformizerForm ^ n ∈ 𝔰 S) ∧
      ∀ A T, IsLevelChartGeneratingIdeal M X 𝔱 A T → ∀ S ∈ spec (M.restrictSubalgebra A), 𝔰 S = span S T

def BlowupChartDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
    (X : ModelSpace g.vE K) (𝔱 : IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation → IsSeparatedVariety X →
    IsSeparatedVariety (normalizedBlowup X 𝔱) → IsCoveredByFormCharts M (normalizedBlowup X 𝔱) → ∀ A T, IsLevelChartGeneratingIdeal M X 𝔱 A T → ∀ t ∈ T, t ≠ 0 →
      IsChartDefinedOverForm M (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t)) ∧
      M.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart A (M.incl '' T) (M.incl t)) = Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupChart (M.restrictSubalgebra A) T t

def BlowupCommutesWithDescent : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
    (X : ModelSpace g.vE K) (𝔱 : IdealSheaf g.vE K) (𝔰 : IdealSheaf M.valuation M.FormField), Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties M.valuation → IsSeparatedVariety X →
    IsSeparatedVariety (M.formSpace X) → IsSeparatedVariety (normalizedBlowup X 𝔱) → IsCoveredByFormCharts M X → IdealHasFormOnCharts M X 𝔱 → IsCoveredByFormCharts M (normalizedBlowup X 𝔱) →
    (∀ A T, IsLevelChartGeneratingIdeal M X 𝔱 A T → ∀ S ∈ spec (M.restrictSubalgebra A), 𝔰 S = span S T) →
    normalizedBlowup (M.formSpace X) 𝔰 = M.formSpace (normalizedBlowup X 𝔱)

theorem formModel_model_eq_formSpace {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    {M : FunctionFieldFormOver g B K} {X : ModelSpace g.vE K} (s : FormModel M X) : s.𝒳 = M.formSpace X := by
  ext S
  constructor
  · intro hS
    obtain ⟨R, hR, rfl⟩ := s.loc S hS
    exact ⟨R, hR, rfl⟩
  · rintro ⟨R, hR, rfl⟩
    exact s.sub R hR

end Desingularization.SemistableReduction.LevelIdeals
