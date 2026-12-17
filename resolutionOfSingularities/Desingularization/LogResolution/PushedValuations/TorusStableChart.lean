import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.PushedToricRefinement
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedRefinement
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
def TorusStableOnRefinedChart : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n),
    StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1} (X : ChartTower p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuationWithFamilies X)
    (M : IntermediateField k Ω), adjoinTuple (adjoinTuple K₀ T) a ≤ M → IsSmall M →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1) →
  ∀ (b : Fin nA → Ω) (rb : Fin nA → ℝ≥0) (K₀' : IntermediateField k Ω) (T₁ : Fin (j + 1 + nA) → Ω) (n₁ : ℕ)
    (St₁ : FlowConfiguration Y.pushedGround K₀' (j + 1 + nA) T₁ (N + X.e) (Fin.append a Y.c) n₁),
    (∀ i, 0 < rb i ∧ rb i < 1) →
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b rb →
    (∃ hK₀ : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u], K₀' = (Y.Q.comp (inclusion hK₀)).fieldRange) →
    (∀ i (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Ω) = T i → T₁ (Fin.castAdd nA (Fin.castAdd 1 i)) = Y.Q f) →
    T₁ (Fin.castAdd nA (Fin.natAdd j 0)) = Y.u → (∀ i, T₁ (Fin.natAdd (j + 1) i) = b i) →
    adjoinTuple K₀' T₁ = adjoinTuple Y.Q.fieldRange b → StabilizingChartTheoremCorankSucc.IsInductionLevel Y.pushedGround K₀' T₁ (Fin.append a Y.c) →
    (∃ ιF : Fin n → Fin n₁, ∀ t, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family (ιF t)).g f = (Y.FF₁ t).g f) ∧
      ∀ i, (St₁.family (ιF t)).g (b i) = b i) →
    (∃ t₁, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family t₁).g f = Y.Θp.g f) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∃ (t₁ : Fin n₁) (l : Fin N),
      (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g Y.u = Y.u * (1 + a l) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) →
    (∀ i, ∃ (t₁ : Fin n₁) (l : Fin N), (∀ f ∈ Y.Q.fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g (b i) = b i * (1 + a l) ∧ ∀ i', i' ≠ i → (St₁.family t₁).g (b i') = b i') →
  ∀ (M₁ : IntermediateField k Ω),
    ∀ (s'' : ℕ) (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (C'' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
      (FF'' : Fin n₁ → AutomorphismFamily Y.pushedGround (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)),
      C''.IsCenterOfFiniteType Y.pushedGround → (∀ i, 0 < c'' i ∧ c'' i < 1) → IsGaussTuple (normValuation Ω) (M₁ ⊔ adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c)).val u'' c'' →
      (∀ t, (∀ f ∈ adjoinTuple K₀' T₁, (FF'' t).g f = (St₁.family t).g f) ∧ (∀ i, (FF'' t).g (u'' i) = u'' i) ∧
        IsStableAt Y.pushedGround C'' (Fin.append a Y.c) (FF'' t).g) →
      (∀ (Φ : AutomorphismFamily Y.pushedGround (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)) i, Φ.IsTorusAction (adjoinTuple K₀' T₁) u'' i →
        IsStableAt Y.pushedGround C'' (Fin.append a Y.c) Φ.g) →
      ∀ g, IsTorusAction (Set.range fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range (Fin.append b u''))) a g →
        MapsCenterToHenselization Y.pushedGround C'' a g
end Desingularization.LogResolution.PushedBall.PushedRefinement
