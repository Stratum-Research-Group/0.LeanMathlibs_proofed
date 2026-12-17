import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.PushedValuationInduction
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
def TorusStableAtLaterChart : Prop := ∀ [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeExtension k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration K₀ j T N a n),
    StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) (adjoinParams K₀ T)) Ω 1} (X : ChartTower p (adjoinParams K₀ T) a St.family ℓA) (Y : PushedValuationData X)
    (M : IntermediateField k Ω), adjoinParams (adjoinParams K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinParams (adjoinParams K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) →
  ∀ (b : Fin nA → Ω) (rb : Fin nA → ℝ≥0) (K₀' : IntermediateField k Ω) (T₁ : Fin (j + 1 + nA) → Ω) (n₁ : ℕ)
    (St₁ : FlowConfiguration K₀' (j + 1 + nA) T₁ (N + X.e) (Fin.append a Y.c) n₁),
    (∀ i, 0 < rb i ∧ rb i < 1) →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinParams (adjoinParams (adjoinParams K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b rb →
    (∃ hK₀ : K₀ ≤ adjoinParams (adjoinParams K₀ T) ![Y.u], K₀' = (Y.Q.comp (inclusion hK₀)).fieldRange) →
    (∀ i (f : adjoinParams (adjoinParams K₀ T) ![Y.u]), (f : Ω) = T i → T₁ (Fin.castAdd nA (Fin.castAdd 1 i)) = Y.Q f) →
    T₁ (Fin.castAdd nA (Fin.natAdd j 0)) = Y.u → (∀ i, T₁ (Fin.natAdd (j + 1) i) = b i) →
    adjoinParams K₀' T₁ = adjoinParams Y.Q.fieldRange b → StabilizingGaussExtensionCorankSucc.InductionDatumHypotheses K₀' T₁ (Fin.append a Y.c) →
    (∃ ιF : Fin n → Fin n₁, ∀ t, (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), (St₁.family (ιF t)).g f = (Y.FF₁ t).g f) ∧
      ∀ i, (St₁.family (ιF t)).g (b i) = b i) →
    (∃ t₁, (∀ f ∈ adjoinParams Y.Q.fieldRange (Fin.append a Y.c), (St₁.family t₁).g f = Y.Θp.g f) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∃ (t₁ : Fin n₁) (l : Fin N),
      (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : adjoinParams K₀ T ≤ adjoinParams (adjoinParams K₀ T) ![Y.u]))).fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g Y.u = Y.u * (1 + a l) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∀ i, ∃ (t₁ : Fin n₁) (l : Fin N), (∀ f ∈ Y.Q.fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g (b i) = b i * (1 + a l) ∧ ∀ i', i' ≠ i → (St₁.family t₁).g (b i') = b i') →
  ∀ (M₁ : IntermediateField k Ω),
    ∀ (s'' : ℕ) (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (C'' : ValuationChart (normValuation Ω) (adjoinParams (adjoinParams K₀' T₁) u''))
      (FF'' : Fin n₁ → ParameterFamily (adjoinParams (adjoinParams K₀' T₁) u'') (Fin.append a Y.c)),
      (∀ i, 0 < c'' i ∧ c'' i < 1) → IsGaussTuple (normValuation Ω) (M₁ ⊔ adjoinParams (adjoinParams K₀' T₁) (Fin.append a Y.c)).val u'' c'' →
      (∀ t, (∀ f ∈ adjoinParams K₀' T₁, (FF'' t).g f = (St₁.family t).g f) ∧ (∀ i, (FF'' t).g (u'' i) = u'' i) ∧
        IsStableUnder C'' (Fin.append a Y.c) (FF'' t).g) →
      (∀ (Φ : ParameterFamily (adjoinParams (adjoinParams K₀' T₁) u'') (Fin.append a Y.c)) i, Φ.IsTorusAction (adjoinParams K₀' T₁) u'' i →
        IsStableUnder C'' (Fin.append a Y.c) Φ.g) →
      ∀ g, IsNormPreservingTorusAction (Set.range fun f : adjoinParams K₀ T => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range (Fin.append b u''))) a g →
        IsStable C'' a g
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.PushedValuationInduction
