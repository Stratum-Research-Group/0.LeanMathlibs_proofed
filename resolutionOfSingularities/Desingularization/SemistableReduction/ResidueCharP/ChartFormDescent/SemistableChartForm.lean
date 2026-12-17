import Desingularization.SemistableReduction.ResidueCharP.SemistableBlowups.SemistableReductionImplications
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LogChartDefs
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def standardSimplexMonoid {k : Type u} [Field k] (vk : Valuation k ℝ≥0) (ϖ : k) (r : ℕ) : Set (k × (Fin r → ℤ)) :=
  {q | vk q.1 ≤ 1 ∧ ∀ i, vk (q.1 * ϖ ^ q.2 i) ≤ 1}

def IsSemistableLogChartAt {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (A' : Subalgebra M.valuation.integer M.FormField) : Prop :=
  ∃ (r c d : ℕ) (e : Fin r → M.FormFieldˣ) (y : Fin c → M.FormField) (W : Fin d → M.FormField),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart M.uniformizerIdeal A' e (standardSimplexMonoid M.valuation M.subfieldUniformizer r) y W (M.subfieldUniformizer, 0)

def IsGenericFiberChartAt {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (A' : Subalgebra M.valuation.integer M.FormField) : Prop :=
  ∃ (c d : ℕ) (y : Fin c → M.FormField) (W : Fin d → M.FormField),
    Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart M.uniformizerIdeal A' (r := 0) (fun i => i.elim0) Set.univ y W (1, 0)

def HasSemistableLogChartCover {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) : Prop :=
  ∃ s : Set (Subalgebra g.vE.integer K), s.Finite ∧ V = (⋃ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A) ∧
    ∀ A ∈ s, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ IsChartDefinedOverForm M A ∧ (IsSemistableLogChartAt M (M.restrictSubalgebra A) ∨ IsGenericFiberChartAt M (M.restrictSubalgebra A))

def SemistableChartData {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (M : FunctionFieldFormOver g B K) (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (𝔱 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) : Prop :=
  IsCoveredByFormCharts M X ∧ IdealHasFormOnCharts M X 𝔱 ∧ HasSemistableLogChartCover M (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X 𝔱)

def SemistableReductionChartForm {kk : Type u} [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
    (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ M₁ : ∀ i, FunctionFieldFormOver g B (K i),
    ∃ (M₀ : DiscreteSubfieldOver g B) (M : ∀ i, FunctionFieldFormOver g B (K i)) (𝔱 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, M₁ i ≤ M i) ∧
      (∀ i, (M i).toDiscreteSubfieldOver = M₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (X i) (𝔱 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (X i) (𝔱 i) (groundConstantIdealOnBase g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (𝔱 i))) ∧
      ∀ i, SemistableChartData (M i) (X i) (𝔱 i)

def ExistsLevelFormAboveSmallForm : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] (F : FunctionFieldFormOverFracField g K),
    ∃ L : FunctionFieldForm g K, FormLE F L

def ChartSpecDescends : Prop :=
  ∀ (kk : Type u) [Field kk] (g : RankOneBase kk) (B : Subfield g.Eb) (K : Type u) [Field K] [Algebra g.Eb K] (M : FunctionFieldFormOver g B K)
    (A : Subalgebra g.vE.integer K), Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsChartDefinedOverForm M A →
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart (M.restrictSubalgebra A) ∧ M.restrictSubalgebra '' Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec (M.restrictSubalgebra A)

def RegularSemistableOfSemistableLogChart : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk], Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.E₀ vk = ⊤ →
    ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (A : Subalgebra vk.integer K) (r c d : ℕ)
      (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A e (standardSimplexMonoid vk (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk) r) y W (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk, 0) →
      ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsRegularAndSemistableAt (algebraMap k K (Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield.ϖ₀ vk)) S

def RegularOfGenericFiberChart : Prop :=
  ∀ (k : Type u) [Field k] (vk : Valuation k ℝ≥0) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk],
    ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K) (A : Subalgebra vk.integer K) (c d : ℕ)
      (y : Fin c → K) (W : Fin d → K),
      Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A (r := 0) (fun i => i.elim0) Set.univ y W (1, 0) →
      ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A, IsRegularLocalRing S ∧ ∀ a : k, a ≠ 0 → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S (algebraMap k K a)

theorem HasSemistableLogChartCover.isCoveredByFormCharts {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    {M : FunctionFieldFormOver g B K} {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (h : HasSemistableLogChartCover M V) : IsCoveredByFormCharts M V := by
  obtain ⟨s, hs, hV, hA⟩ := h
  exact ⟨s, hs, fun A hAs => ⟨(hA A hAs).1, (hA A hAs).2.1⟩, hV⟩

end Desingularization.SemistableReduction.LevelIdeals
