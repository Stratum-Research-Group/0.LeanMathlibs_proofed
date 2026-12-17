import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.ResidueCharP.SemistableReductionDefs
import Desingularization.SemistableReduction.LevelModels.SemistableReductionCriteria.SemistableReductionImplications
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

def IsFunctionField {kk : Type u} [Field kk] (g : RankOneBase kk) (K : Type u) [Field K] [Algebra g.Eb K] : Prop :=
  ∃ s : Finset K, IntermediateField.adjoin g.Eb (s : Set K) = ⊤

def IsSemistableForm {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K]
    (L : FunctionFieldFormOver g B K) (S : Subalgebra L.valuation.integer L.FormField) : Prop :=
  ∃ C : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.LogCoordinates S (L.uniformizerIdeal S), C.m = 0 ∨
    ∀ q : L.E × (Fin C.r → ℤ), q ∈ C.monoid ↔ L.valuation q.1 ≤ 1 ∧ ∀ i, L.valuation (q.1 * L.subfieldUniformizer ^ q.2 i) ≤ 1

def IsRegularAndSemistableAt {k : Type u} [Field k] {vk : Valuation k ℝ≥0} {K : Type u} [Field K] [Algebra k K] (ϖ : K)
    (S : Subalgebra vk.integer K) : Prop :=
  IsRegularLocalRing S ∧ ϖ ∈ S ∧ (ϖ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S →
    ∃ (m : ℕ) (z : Fin m → S) (I : Finset (Fin m)) (e : K), I.Nonempty ∧
      (∀ x : S, x ∈ Ideal.span (Set.range z) ↔ (x : K) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn S) ∧
      ringKrullDim S = m ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn S e ∧ ϖ = e * ∏ i ∈ I, (z i : K))

def ExistsGoodNormalizedBlowup {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (K : Type u) [Field K] [Algebra g.Eb K] (X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K), IsFunctionField g K → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety X →
    (∀ R ∈ X, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R) →
    ∃ I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf X I ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn X I (groundConstantIdealOnBase g K) ∧
      Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I) ∧ ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X I, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g K) R

def ExistsSemistableMonomialRefinement {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (V : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (V i)) →
    (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (𝔨 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, L₁ i ≤ L i) ∧
      (∀ i, (L i).toDiscreteSubfieldOver = L₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (V i) (𝔨 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (V i) (𝔨 i) (groundConstantIdealOnBase g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      (∀ i, ∀ R ∈ V i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsMonomialIdeal (groundConstantIdealOnBase g (K i)) (𝔨 i) R) ∧
      (∀ i, ∀ R ∈ V i, 𝔨 i R = (L i).extendIdeal R {m | (L i).incl m ∈ 𝔨 i R ∧ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials (L i).uniformizerIdeal ((L i).restrictSubalgebra R)}) ∧
      (∀ i, IsCoveredByFormCharts (L i) (V i) ∧ IdealHasFormOnCharts (L i) (V i) (𝔨 i) ∧ IsCoveredByFormCharts (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i))) ∧
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (V i) (𝔨 i), IsVertical g R → IsPointDefinedOverForm (L i) R ∧ IsSemistableForm (L i) ((L i).restrictSubalgebra R)

def ExistsSemistableBlowupForm {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
    (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ L₁ : ∀ i, FunctionFieldForm g (K i),
    ∃ (L₀ : DiscreteSubfield g) (L : ∀ i, FunctionFieldForm g (K i)) (𝔱 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE (K i)), (∀ i, L₁ i ≤ L i) ∧
      (∀ i, (L i).toDiscreteSubfieldOver = L₀) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf (X i) (𝔱 i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn (X i) (𝔱 i) (groundConstantIdealOnBase g (K i)) ∧
        Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (𝔱 i))) ∧
      (∀ i, IsCoveredByFormCharts (L i) (X i) ∧ IdealHasFormOnCharts (L i) (X i) (𝔱 i) ∧ IsCoveredByFormCharts (L i) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (𝔱 i))) ∧
      (∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (𝔱 i), ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) ∧
      ∀ i, ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (X i) (𝔱 i), IsVertical g R → IsPointDefinedOverForm (L i) R ∧ IsSemistableForm (L i) ((L i).restrictSubalgebra R)

def ExistsRegularSemistableBlowupOverFracField {kk : Type u} [Field kk] (g : RankOneBase kk) : Prop :=
  ∀ (h : ℕ) (K : Fin h → Type u) [∀ i, Field (K i)] [∀ i, Algebra g.Eb (K i)]
    (X : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE (K i)), (∀ i, IsFunctionField g (K i)) → (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (X i)) →
    (∀ i, ∀ R ∈ X i, ¬ IsVertical g R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasLogCoordinates (groundConstantIdealOnBase g (K i)) R) → ∀ F₁ : ∀ i, FunctionFieldFormOverFracField g (K i),
    ∃ (F₀' : DiscreteSubfieldOverFracField g) (F : ∀ i, FunctionFieldFormOverFracField g (K i)) (𝔰 : ∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf (F i).valuation (F i).FormField) (N : ℕ), (∀ i, F₁ i ≤ F i) ∧
      (∀ i, (F i).toDiscreteSubfieldOver = F₀') ∧
      (∀ i, IsCoveredByFormCharts (F i) (X i) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety ((F i).formSpace (X i)) ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf ((F i).formSpace (X i)) (𝔰 i)) ∧
      (∀ i, ∀ S ∈ (F i).formSpace (X i), (F i).uniformizerForm ^ N ∈ 𝔰 i S) ∧
      (∀ i, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i))) ∧
      ∀ i, ∀ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup ((F i).formSpace (X i)) (𝔰 i), IsRegularAndSemistableAt (F i).uniformizerForm S

end Desingularization.SemistableReduction.LevelIdeals
