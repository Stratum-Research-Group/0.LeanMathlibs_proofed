import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizedBlowupForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.NormalizationForms

open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsDiscreteAlgebraicBase {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) : Prop :=
  g.π ∈ B ∧ (∀ x : g.Eb, IsAlgebraic B x) ∧ ∀ x ∈ B, g.vE x < 1 → ∃ y ∈ B, g.vE y ≤ 1 ∧ x = g.π * y

def LinearIndepOverLevelFieldOverSubfield {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} (L : DiscreteSubfieldOver g B) {m : ℕ} (e : Fin m → g.Eb) : Prop :=
  ∀ a : Fin m → g.Eb, (∀ j, a j ∈ L.E) → ∑ j, a j * e j = 0 → ∀ j, a j = 0

def IntegersSplitOverLevelIntegersOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (L : DiscreteSubfieldOver g B) (n : ℕ) (c : Fin n → g.Eb), (∀ i, g.vE (c i) ≤ 1) →
    ∃ (m : ℕ) (e : Fin (m + 1) → g.Eb) (a : Fin n → Fin (m + 1) → g.Eb), e 0 = 1 ∧ (∀ j, g.vE (e j) ≤ 1) ∧
      LinearIndepOverLevelFieldOverSubfield L e ∧ (∀ i j, a i j ∈ L.E ∧ g.vE (a i j) ≤ 1) ∧ ∀ i, c i = ∑ j, a i j * e j

def LinearIndepOverFieldFormOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K) (m : ℕ)
    (e : Fin m → g.Eb) (y : Fin m → L.FormField), LinearIndepOverLevelFieldOverSubfield L.toDiscreteSubfieldOver e →
    ∑ j, algebraMap g.Eb K (e j) * L.incl (y j) = 0 → ∀ j, y j = 0

def FieldFormSpannedByLevelFieldOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldFormOver g B K), L ≤ L' →
    ∀ y' : L'.FormField, ∃ (n : ℕ) (c : Fin n → g.Eb) (f : Fin n → L.FormField), (∀ i, c i ∈ L'.E) ∧
      L'.incl y' = ∑ i, algebraMap g.Eb K (c i) * L.incl (f i)

def FieldFormExistsOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K],
    IsDiscreteAlgebraicBase g B → Algebra.EssFiniteType g.Eb K → Nonempty (FunctionFieldFormOver g B K)

def FieldFormsDirectedOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K], IsDiscreteAlgebraicBase g B →
    (∀ L L' : FunctionFieldFormOver g B K, ∃ L'' : FunctionFieldFormOver g B K, L ≤ L'' ∧ L' ≤ L'') ∧
    (∀ (L : FunctionFieldFormOver g B K) (x : K), ∃ L' : FunctionFieldFormOver g B K, L ≤ L' ∧ ∃ y : L'.FormField, L'.incl y = x) ∧
    (∀ (L : FunctionFieldFormOver g B K) (c : g.Eb), ∃ L' : FunctionFieldFormOver g B K, L ≤ L' ∧ c ∈ L'.E)

def AdjoinHasFormOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (s : Finset L.FormField),
    IsChartDefinedOverForm L (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) ∧
    L.restrictSubalgebra (Algebra.adjoin g.vE.integer (L.incl '' (s : Set L.FormField))) = Algebra.adjoin L.valuation.integer ((s : Set L.FormField))

def FormOfNormalizationEqIntegralClosureOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → IsChartDefinedOverForm L (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) →
    ∀ y : L.FormField, y ∈ L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization A) ↔ IsIntegral (L.restrictSubalgebra A) y

def ModuleFiniteIffFormFiniteOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A B : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → IsChartDefinedOverForm L B → A ≤ B →
    ((∃ s : Finset K, (B : Set K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A (s : Set K)) ↔
      ∃ s : Finset L.FormField, (L.restrictSubalgebra B : Set L.FormField) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) (s : Set L.FormField))

def FormNormalOfNormalChartOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → (∀ x : K, IsIntegral A x → x ∈ A) →
    (∀ y : L.FormField, IsIntegral (L.restrictSubalgebra A) y → y ∈ L.restrictSubalgebra A) ∧
    (∀ (b : K) (m : ℕ), b ∈ A → 0 < m →
      (∃ c : g.Eb, g.vE c < 1 ∧ b ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) →
      ∃ c : g.Eb, g.vE c < 1 ∧ b ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span A {algebraMap g.Eb K c}) ∧
    (∀ (y : L.FormField) (m : ℕ), y ∈ L.restrictSubalgebra A → 0 < m → y ^ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) {L.uniformizerForm} →
      y ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra A) {L.uniformizerForm})

def IsIdealFormOverSubfield {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldFormOver g B K}
    {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (s : FormModel L X) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (𝔍 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : Prop :=
  (∀ R ∈ X, IsIdealDefinedOverForm L R (J R) ∧ 𝔍 (L.restrictSubalgebra R) = L.restrictSet (J R)) ∧ ∀ S ∈ s.𝒳, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S L.uniformizerForm → (1 : L.FormField) ∈ 𝔍 S

def HasFormMonotoneOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L L' : FunctionFieldFormOver g B K), L ≤ L' →
    (∀ A : Subalgebra g.vE.integer K, IsChartDefinedOverForm L A → IsChartDefinedOverForm L' A) ∧
    (∀ (R : Subalgebra g.vE.integer K) (I : Set K), IsIdealDefinedOverForm L R I → IsIdealDefinedOverForm L' R I)

def FormOfLocalizationEqOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A : Subalgebra g.vE.integer K) (p : Ideal A), p.IsPrime → IsChartDefinedOverForm L A →
    L.restrictSubalgebra (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A p) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt (L.restrictSubalgebra A) (p.comap (L.restrictSubalgebraHom A))

def ExistsPrimeLyingOverOverSubfield : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (L : FunctionFieldFormOver g B K)
    (A : Subalgebra g.vE.integer K), IsChartDefinedOverForm L A → ∀ q : Ideal (L.restrictSubalgebra A), q.IsPrime → ∃ p : Ideal A, p.IsPrime ∧ p.comap (L.restrictSubalgebraHom A) = q

end Desingularization.SemistableReduction.LevelIdeals
