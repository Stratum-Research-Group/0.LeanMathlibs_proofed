import Desingularization.SemistableReduction.LevelModels.SpreadingOut.SpreadingOut
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.FractionalColonDescent
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelSubrings

def NormalChartHasNormalReducedLevelForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOver L A → (∀ x : K, IsIntegral A x → x ∈ A) →
    (∀ y : L.formField, IsIntegral (L.comapSubalgebra A) y → y ∈ L.comapSubalgebra A) ∧
    (∀ (b : K) (m : ℕ), b ∈ A → 0 < m →
      (∃ c : g.Eb, g.vE c < 1 ∧ b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
      ∃ c : g.Eb, g.vE c < 1 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) ∧
    (∀ (y : L.formField) (m : ℕ), y ∈ L.comapSubalgebra A → 0 < m → y ^ m ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra A) {L.formUniformizer} →
      y ∈ Desingularization.LogRegularModels.spanIn (L.comapSubalgebra A) {L.formUniformizer})

def IsIdealForm {kk : Type u} [Field kk] {g : ValuedGround kk} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField) : Prop :=
  (∀ R ∈ X, IsIdealDefinedOver L R (J R) ∧ 𝔍 (L.comapSubalgebra R) = L.comapSet (J R)) ∧ ∀ S ∈ s.𝒳, Desingularization.LogRegularModels.IsUnitIn S L.formUniformizer → (1 : L.formField) ∈ 𝔍 S

def EventuallyExistsIdealForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K]
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (uniformizerIdeal g K) → Nonempty (FunctionFieldForm g K) →
    ForAllLargeForms fun L : FunctionFieldForm g K => ∀ s : SpreadingOut L X, ∃ 𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField,
      Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 ∧ Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal ∧ IsIdealForm s J 𝔍

def ExistsIdealWithLevelForm : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 → Desingularization.LogRegularModels.IsCosupportedIn s.𝒳 𝔍 L.uniformizerIdeal →
    ∃ J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X J (uniformizerIdeal g K) ∧ IsIdealForm s J 𝔍 ∧
      ∀ R ∈ X, J R = L.spanImage R (𝔍 (L.comapSubalgebra R))

def NormalizedBlowupLiesOverLevelModel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 → IsIdealForm s J 𝔍 →
    (∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, ∃ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R') S') ∧
    (∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, L.subfieldIntegers ⊆ (S' : Set L.formField) →
      ∃ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J, Desingularization.LogRegularModels.Dominates (L.comapSubalgebra R') S')

def NormalizedBlowupSpreadsOutOfReducedFiber : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 → IsIdealForm s J 𝔍 →
    (∀ S' ∈ Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍, ∀ (y : L.formField) (m : ℕ), y ∈ S' → y ^ m ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer} → 0 < m →
      y ∈ Desingularization.LogRegularModels.spanIn S' {L.formUniformizer}) →
    ∃ s' : SpreadingOut L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J), s'.𝒳 = Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍

def NormalizedBlowupSpreadsOutOfSpaceIsOfLevel : Prop :=
  ∀ (kk : Type u) [Field kk] [IsAlgClosed kk] (g : ValuedGround kk) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldForm g K)
    (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (s : SpreadingOut L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.LogRegularModels.IdealSheaf kk L.formField),
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X J → Desingularization.LogRegularModels.IsCoherentIdeal s.𝒳 𝔍 → IsIdealForm s J 𝔍 →
    SpaceIsOfLevel L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) →
    ∃ s' : SpreadingOut L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J), s'.𝒳 = Desingularization.LogRegularModels.normalizedBlowup s.𝒳 𝔍

end Desingularization.SemistableReduction.LevelSubrings
