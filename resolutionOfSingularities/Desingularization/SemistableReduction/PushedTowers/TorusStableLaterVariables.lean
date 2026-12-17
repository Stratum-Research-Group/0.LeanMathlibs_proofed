import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.PushedInductionData
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
def TorusStableOfLaterVariables : Prop := ∀ [Desingularization.PerfectBaseField k] [CompleteSpace Ω] [IsAlgClosed Ω], LargeField k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FormalFlowConfiguration K₀ j T N a n),
    FlowStabilizationCorankSucc.InductionDatumCondition K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1} (X : ChartTowerData p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuation X)
    (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → Algebra.trdeg k M < Cardinal.aleph0 →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) →
  ∀ (b : Fin nA → Ω) (rb : Fin nA → ℝ≥0) (K₀' : IntermediateField k Ω) (T₁ : Fin (j + 1 + nA) → Ω) (n₁ : ℕ)
    (St₁ : FormalFlowConfiguration K₀' (j + 1 + nA) T₁ (N + X.e) (Fin.append a Y.c) n₁),
    (∀ i, 0 < rb i ∧ rb i < 1) →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b rb →
    (∃ hK₀ : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u], K₀' = (Y.Q.comp (inclusion hK₀)).fieldRange) →
    (∀ i (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Ω) = T i → T₁ (Fin.castAdd nA (Fin.castAdd 1 i)) = Y.Q f) →
    T₁ (Fin.castAdd nA (Fin.natAdd j 0)) = Y.u → (∀ i, T₁ (Fin.natAdd (j + 1) i) = b i) →
    adjoinTuple K₀' T₁ = adjoinTuple Y.Q.fieldRange b → FlowStabilizationCorankSucc.InductionDatumCondition K₀' T₁ (Fin.append a Y.c) →
    (∃ ιF : Fin n → Fin n₁, ∀ t, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family (ιF t)).g f = (Y.FF₁ t).g f) ∧
      ∀ i, (St₁.family (ιF t)).g (b i) = b i) →
    (∃ t₁, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family t₁).g f = Y.Θp.g f) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∃ (t₁ : Fin n₁) (l : Fin N),
      (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g Y.u = Y.u * (1 + a l) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∀ i, ∃ (t₁ : Fin n₁) (l : Fin N), (∀ f ∈ Y.Q.fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g (b i) = b i * (1 + a l) ∧ ∀ i', i' ≠ i → (St₁.family t₁).g (b i') = b i') →
  ∀ (M₁ : IntermediateField k Ω),
    ∀ (s'' : ℕ) (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (C'' : MonomialChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
      (FF'' : Fin n₁ → IsometricFamily (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)),
      (∀ i, 0 < c'' i ∧ c'' i < 1) → IsGaussTuple (normValuation Ω) (M₁ ⊔ adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c)).val u'' c'' →
      (∀ t, (∀ f ∈ adjoinTuple K₀' T₁, (FF'' t).g f = (St₁.family t).g f) ∧ (∀ i, (FF'' t).g (u'' i) = u'' i) ∧
        StableAt C'' (Fin.append a Y.c) (FF'' t).g) →
      (∀ (Φ : IsometricFamily (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)) i, Φ.IsTorus (adjoinTuple K₀' T₁) u'' i →
        StableAt C'' (Fin.append a Y.c) Φ.g) →
      ∀ g, IsTorusAction (Set.range fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range (Fin.append b u''))) a g →
        IsStableInHenselization C'' a g
end Desingularization.SemistableReduction.FormalFlows.PushedInductionDatum
