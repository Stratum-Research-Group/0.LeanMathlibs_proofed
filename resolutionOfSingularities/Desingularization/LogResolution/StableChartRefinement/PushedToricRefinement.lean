import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.StabilizingChartCorankInduction
import Desingularization.LogResolution.StableChartRefinement.ToricRefinementTower
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedRefinement

section
variable (k κ : Type u) [Field k] [Field κ] [Algebra k κ]

def ExistsTowerAndPushedValuation : Prop := ∀ κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ), ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed κ] (p : ℕ) [Fact p.Prime] [CharP k p] [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)], IsLargeHahnField k (Desingularization.AbsorbingWords.RealHahnSeries κ) →
  ∀ {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N : ℕ} {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {n : ℕ}
    (St : FlowConfiguration κg K₀ j T N a n) (t₀ : Fin n) (j₀ : Fin N) (_ : AdditiveWords.EntireAdditiveFamilyData (St.family t₀) j₀),
    StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a → 0 < corank κg (adjoinTuple K₀ T) →
  ∀ {M : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {g : ℝ≥0} {A : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {Ψ : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ)},
    StabilizingChartTheoremCorankSucc.IsInductionInput κg K₀ T a M g A Ψ →
    ∃ (nA : ℕ) (lA : Fin nA → Fin St.m) (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
      (C₁ : ValuationChart (normValuation _) (adjoinTuple K₀ T)) (ρA : ℝ≥0),
      Function.Injective lA ∧ (∀ l, ¬ (St.Ax l).IsTightAt (St.Ax l).radius ↔ ∃ i, lA i = l) ∧
      (∀ i, IsLetterOfFamily (St.family (St.fam (lA i))) (St.par (lA i)) (ℓA i) ∧
        ∀ P s, PreservesValuation (normValuation _) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f z : adjoinTuple K₀ T), (z : Desingularization.AbsorbingWords.RealHahnSeries κ) = T (St.var (lA i)) →
          (f : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ (St.Ax (lA i)).Sg →
          HasSum (fun e => P (PowerSeries.coeff e ((St.Ax (lA i)).τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) ∧
      1 < ρA ∧ (∀ l, (St.Ax l).radius * ρA < 1) ∧ C₁.HasMonomialDenominators A ∧
      (∀ l (B : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ)), IsAffineModel κg (normValuation _) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set _) = centerLocalization (normValuation _) B →
        C₁.HasMonomialDenominators B) ∧
      ∀ E : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ), (∀ x ∈ E, x ∈ adjoinTuple K₀ T ∧ x ≠ 0) →
      ∃ (X : ChartTower p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuationWithFamilies X), X.C₁ = C₁ ∧ X.ρA = ρA ∧
        X.ρA * ‖((X.νA : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ)‖₊ = 1 ∧ (∀ x ∈ E, X.C₂.IsAdaptedMonomial x) ∧
        (∀ i, X.C₂.IsAdaptedMonomial (T (St.var (lA i)) / ((X.νA : adjoinTuple K₀ T) : Desingularization.AbsorbingWords.RealHahnSeries κ))) ∧
        IsGaussTuple (normValuation _) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsLevelAtPushedValuation : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n),
    StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1} (X : ChartTower p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuationWithFamilies X)
    (lA : Fin nA → Fin St.m),
    (∀ l, ((St.Ax l).Sg : Set Ω) ⊆ X.C₁.R) → (∀ l, ((St.Ax l).lawc : Ω) ∈ X.C₂.R) →
  ∀ γ : ℝ≥0, 1 < γ →
    (∀ i, (St.Ax (lA i)).radius < (St.Ax (lA i)).cap → ∃ (f : adjoinTuple K₀ T) (e : ℕ) (t : ℝ≥0), t < (St.Ax (lA i)).radius * γ ∧
      ‖(f : Ω)‖₊ < ‖(St.Ax (lA i)).coeff e f‖₊ * t ^ e ∧ X.C₂.IsMonomial (f : Ω) ∧ X.C₂.IsMonomial ((St.Ax (lA i)).coeff e f)) →
  ∀ M₀ : IntermediateField k Ω, IsSmall M₀ →
  ∃ (b : Fin nA → Ω) (rb : Fin nA → ℝ≥0) (K₀' : IntermediateField k Ω) (T₁ : Fin (j + 1 + nA) → Ω) (n₁ : ℕ)
    (St₁ : FlowConfiguration Y.pushedGround K₀' (j + 1 + nA) T₁ (N + X.e) (Fin.append a Y.c) n₁) (em : Fin St₁.m ≃ Fin nA),
    (∀ i, 0 < rb i ∧ rb i < 1) ∧
    IsGaussTuple (normValuation Ω) (M₀ ⊔ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange).val b rb ∧
    (∃ hK₀ : K₀ ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u], K₀' = (Y.Q.comp (inclusion hK₀)).fieldRange) ∧
    (∀ i (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]), (f : Ω) = T i → T₁ (Fin.castAdd nA (Fin.castAdd 1 i)) = Y.Q f) ∧
    T₁ (Fin.castAdd nA (Fin.natAdd j 0)) = Y.u ∧ (∀ i, T₁ (Fin.natAdd (j + 1) i) = b i) ∧
    adjoinTuple K₀' T₁ = adjoinTuple Y.Q.fieldRange b ∧
    StabilizingChartTheoremCorankSucc.IsInductionLevel Y.pushedGround K₀' T₁ (Fin.append a Y.c) ∧ corank Y.pushedGround (adjoinTuple K₀' T₁) < corank κg (adjoinTuple K₀ T) ∧
    (∃ ιF : Fin n → Fin n₁, ∀ t, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family (ιF t)).g f = (Y.FF₁ t).g f) ∧
      ∀ i, (St₁.family (ιF t)).g (b i) = b i) ∧
    (∃ t₁, (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), (St₁.family t₁).g f = Y.Θp.g f) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) ∧
    (∃ (t₁ : Fin n₁) (l : Fin N),
      (∀ f ∈ (Y.Q.comp (inclusion (le_sup_left : adjoinTuple K₀ T ≤ adjoinTuple (adjoinTuple K₀ T) ![Y.u]))).fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g Y.u = Y.u * (1 + a l) ∧ ∀ i, (St₁.family t₁).g (b i) = b i) ∧
    (∀ i, ∃ (t₁ : Fin n₁) (l : Fin N), (∀ f ∈ Y.Q.fieldRange, (St₁.family t₁).g f = f) ∧
      (St₁.family t₁).g (b i) = b i * (1 + a l) ∧ ∀ i', i' ≠ i → (St₁.family t₁).g (b i') = b i') ∧
    (∀ i', St₁.var i' = Fin.natAdd (j + 1) (em i') ∧ (St₁.Ax i').cap = (St.Ax (lA (em i'))).cap ∧
      rb (em i') = (St₁.Ax i').radius ∧ (St₁.Ax i').radius < (St.Ax (lA (em i'))).radius * γ ∧
      (∀ (f₀ : adjoinTuple K₀ T) (f g : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple K₀' T₁) (e : ℕ), (f : Ω) = f₀ →
        (g : Ω) = (St.Ax (lA (em i'))).coeff e f₀ → (f' : Ω) = Y.Q f → (St₁.Ax i').coeff e f' = Y.Q g) ∧
      ((St₁.Ax i').Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : adjoinTuple (adjoinTuple K₀ T) ![Y.u] => Y.Q f) ''
        {f | (f : Ω) ∈ (St.Ax (lA (em i'))).Sg}) ⊔ Algebra.adjoin k (insert Y.u (Set.range b))) ∧
      ∀ f' : adjoinTuple K₀' T₁, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range b) → (St₁.Ax i').τ f' = PowerSeries.C f') ∧
    (∀ i', ¬ St₁.rigid i') ∧ St₁.V = Set.range (Fin.natAdd (j + 1))
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsRefinementDataAfterPush : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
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
  ∀ γ : ℝ≥0, 1 < γ →
  ∃ (M₁ : IntermediateField k Ω) (A₁ : Subalgebra k Ω) (Ψ₁ : Finset Ω),
    StabilizingChartTheoremCorankSucc.IsInductionInput Y.pushedGround K₀' T₁ (Fin.append a Y.c) M₁ γ A₁ Ψ₁ ∧
    ∀ (s'' : ℕ) (u'' : Fin s'' → Ω) (c'' : Fin s'' → ℝ≥0) (C'' : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K₀' T₁) u''))
      (FF'' : Fin n₁ → AutomorphismFamily Y.pushedGround (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)),
      (∀ i, 0 < c'' i ∧ c'' i < 1) → IsGaussTuple (normValuation Ω) (M₁ ⊔ adjoinTuple (adjoinTuple K₀' T₁) (Fin.append a Y.c)).val u'' c'' →
      C''.HasMonomialDenominators (A₁ ⊔ Algebra.adjoin k (Set.range u'')) → (∀ ψ ∈ Ψ₁, C''.IsAdaptedMonomial ψ) → (∀ i, C''.IsAdaptedMonomial (u'' i)) →
      (∀ t, (∀ f ∈ adjoinTuple K₀' T₁, (FF'' t).g f = (St₁.family t).g f) ∧ (∀ i, (FF'' t).g (u'' i) = u'' i) ∧
        IsStableAt Y.pushedGround C'' (Fin.append a Y.c) (FF'' t).g) →
      (∀ (Φ : AutomorphismFamily Y.pushedGround (adjoinTuple (adjoinTuple K₀' T₁) u'') (Fin.append a Y.c)) i, Φ.IsTorusAction (adjoinTuple K₀' T₁) u'' i →
        IsStableAt Y.pushedGround C'' (Fin.append a Y.c) Φ.g) →
      ∃ (Z : GaussExtension Y) (hm : Z.m = nA + s'') (hF : adjoinTuple (adjoinTuple K₀' T₁) u'' = Z.Qb.fieldRange),
        Z.R₁ = hF ▸ C'' ∧ (∀ i, Z.b i = Fin.append b u'' (Fin.cast hm i)) ∧
        Z.R₁.IsAdaptedMonomial Y.u ∧ (∀ i, Z.R₁.IsAdaptedMonomial (Z.b i)) ∧
        IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) ∧
        (∀ t, ∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
          (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = (Y.FF₁ t).g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
          MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) ∧
        (∃ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) ∧
          (∀ f ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c), g f = Y.Θp.g f) ∧ (∀ i, g (Z.b i) = Z.b i) ∧
          MapsCenterToHenselization Y.pushedGround Z.R₁ (Fin.append a Y.c) g) ∧
        ∀ g, IsTorusAction (Set.range fun f : adjoinTuple K₀ T => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g →
          MapsCenterToHenselization Y.pushedGround Z.R₁ a g
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ChartConditionsFromPushedChart : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K₀ : IntermediateField k Ω} {j : ℕ} {T : Fin j → Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} (St : FlowConfiguration κg K₀ j T N a n),
    StabilizingChartTheoremCorankSucc.IsInductionLevel κg K₀ T a →
  ∀ {p nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) (adjoinTuple K₀ T)) Ω 1} (X : ChartTower p (adjoinTuple K₀ T) a St.family ℓA) (Y : PushedValuationWithFamilies X)
    (Z : GaussExtension Y) (M : IntermediateField k Ω) (A A₂ : Subalgebra k Ω) (Ψ : Finset Ω),
    IsGaussTuple (normValuation Ω) (M ⊔ adjoinTuple (adjoinTuple K₀ T) a).val (Fin.append ![Y.u] Z.b) (Fin.append ![Y.ru] Z.r) →
    IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) A₂ → (X.C₂.R : Set Ω) = centerLocalization (normValuation Ω) A₂ → X.C₁.HasMonomialDenominators A →
    (∀ l (B : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = centerLocalization (normValuation Ω) B → X.C₁.HasMonomialDenominators B) →
  ∀ R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b),
    R₀.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) → (∀ i, R₀.IsMonomial (X.C₂.x i)) →
    R₀.IsAdaptedMonomial Y.u → (∀ i, R₀.IsAdaptedMonomial (Z.b i)) → (∀ ψ ∈ Ψ, R₀.IsAdaptedMonomial ψ) →
    (∀ t, ∀ g : Ω ≃ₐ[k] Ω, (∀ y, ‖g y‖ = ‖y‖) → (∀ f ∈ adjoinTuple (adjoinTuple K₀ T) a, g f = (St.family t).g f) → g Y.u = Y.u →
      (∀ i, g (Z.b i) = Z.b i) → MapsCenterToHenselization κg R₀ a g) →
    (∀ g, IsTorusAction ((adjoinTuple K₀ T : IntermediateField k Ω) : Set Ω) (insert Y.u (Set.range Z.b)) a g → MapsCenterToHenselization κg R₀ a g) →
  ∀ (L : IntermediateField k Ω) (hL : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) Z.b = L),
    L = adjoinTuple (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b) →
    (hL ▸ R₀).HasMonomialDenominators (A ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b))) ∧
    (∀ ψ ∈ Ψ, (hL ▸ R₀).IsAdaptedMonomial ψ) ∧ (∀ i, (hL ▸ R₀).IsAdaptedMonomial (Fin.append ![Y.u] Z.b i)) ∧
    (∀ l (B : Subalgebra k Ω), IsAffineModel κg (normValuation Ω) (adjoinTuple K₀ T) B → ((St.Ax l).Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      (hL ▸ R₀).HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range (Fin.append ![Y.u] Z.b)))) ∧
    (∃ FF' : Fin n → AutomorphismFamily κg L a, ∀ t, (∀ f ∈ adjoinTuple K₀ T, (FF' t).g f = (St.family t).g f) ∧
      (∀ i, (FF' t).g (Fin.append ![Y.u] Z.b i) = Fin.append ![Y.u] Z.b i) ∧ IsStableAt κg (hL ▸ R₀) a (FF' t).g ∧
      ∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple (adjoinTuple K₀ T) a), (FF' t).g f = (St.family t).g f) ∧
    ∀ (Φ : AutomorphismFamily κg L a) i, Φ.IsTorusAction (adjoinTuple K₀ T) (Fin.append ![Y.u] Z.b) i → IsStableAt κg (hL ▸ R₀) a Φ.g

def RingConditionsOfTightTranslation : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ (K : IntermediateField k Ω) (A : FormalFlow K) (N : ℕ) (a : Fin N → Ω) (z : Ω) (jp : Fin N) (Φ : AutomorphismFamily κg K a) {s : ℕ}
    (u : Fin s → Ω) (r : Fin s → ℝ≥0) (C : ValuationChart (normValuation Ω) (adjoinTuple K u)) (Φ' : AutomorphismFamily κg (adjoinTuple K u) a),
    A.IsAffineOver κg → IsValuedFunctionFieldOverGround κg K → IsFull (normValuation Ω) K → IsGaussTuple (normValuation Ω) K.val a 1 → (∀ i, 0 < r i ∧ r i ≤ 1) → IsGaussTuple (normValuation Ω) (adjoinTuple K a).val u r →
    IsFlowFamily A z jp Φ → ‖z‖₊ = A.radius → (∃ f : K, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) → C.IsAdaptedMonomial z →
    (∃ (f : K) (e : ℕ), 0 < e ∧ (f : Ω) ≠ 0 ∧ ‖A.coeff e f‖₊ * A.radius ^ e = ‖(f : Ω)‖₊ ∧ C.IsMonomial (f : Ω) ∧ C.IsMonomial (A.coeff e f)) →
    (∀ f ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a), Φ'.g f = Φ.g f) → (∀ i, Φ'.g (u i) = u i) → IsStableAt κg C a Φ'.g →
    (∀ B : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
      C.HasMonomialDenominators (B ⊔ Algebra.adjoin k (Set.range u))) → (∀ i, C.IsAdaptedMonomial (u i)) →
    ∀ A' : FormalFlow (adjoinTuple K u), A.IsExtensionTo le_sup_left (Set.range u) A' →
      ScaledCoeffsIntegral A' C z ∧ (‖z‖₊ < A.cap → ExistsScaledCoeffUnit A' C z)
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def BallConditionsOfLooseTranslation : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
    {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} (X : ChartTower p K a FF ℓA) (Y : PushedValuationWithFamilies X) (Z : GaussExtension Y) (i : Fin nA)
    (A : FormalFlow K) (z : K),
    (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ (f : K), (f : Ω) ∈ A.Sg →
      HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z * s 0) ^ e) ((ℓA i).act P s f)) →
    (∃ B₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) K B₀ ∧ (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B₀ ∧ X.C₁.HasMonomialDenominators B₀) →
    X.C₂.IsMonomial (z : Ω) → ‖(z : Ω)‖₊ * X.ρA < 1 → X.ρA * ‖((X.νA : K) : Ω)‖₊ = 1 →
    (∃ zν : centerSubring X.C₂, ((zν : K) : Ω) * ((X.νA : K) : Ω) = z) →
  ∀ (A₁ : FormalFlow Z.Qb.fieldRange),
    (∀ (f g : K) (f' : Z.Qb.fieldRange) (e : ℕ), (g : Ω) = A.coeff e f → (f' : Ω) = Y.Q (inclusion le_sup_left f) →
      A₁.coeff e f' = Y.Q (inclusion le_sup_left g)) →
    (A₁.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f : K => Y.Q (inclusion le_sup_left f)) '' {f | (f : Ω) ∈ A.Sg}) ⊔
      Algebra.adjoin k (insert Y.u (Set.range Z.b))) →
    (∀ f' : Z.Qb.fieldRange, ((f' : Ω) = Y.u ∨ (f' : Ω) ∈ Set.range Z.b) → A₁.τ f' = PowerSeries.C f') →
    (A₁.Sg : Set Ω) ⊆ Z.R₁.R →
    (∃ A₀ : Subalgebra k Ω, IsAffineModel Y.pushedGround (normValuation Ω) Z.Qb.fieldRange A₀ ∧ (A₀ : Set Ω) ⊆ A₁.Sg ∧ Z.R₁.HasMonomialDenominators A₀) →
    Y.u ∈ Z.R₁.R → (∀ i, Z.b i ∈ Z.R₁.R) →
  ∀ (z₁ : Ω), z₁ ∈ Set.range Z.b → ‖z₁‖₊ ≤ ‖(z : Ω)‖₊ * X.ρA → Z.R₁.IsMonomial z₁ →
    ScaledCoeffsIntegral A₁ Z.R₁ z₁ → (‖z₁‖₊ < A.cap → ExistsScaledCoeffUnit A₁ Z.R₁ z₁) →
  ∀ (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
    X.C₂.R ≤ R₀.R → (∀ f, X.C₂.IsMonomial f → R₀.IsMonomial f) → R₀.IsMonomial z₁ →
    (∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      ∀ c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X i c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X i c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')) →
  ∀ (A' : FormalFlow (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), A.IsExtensionTo (le_sup_left.trans le_sup_left) (insert Y.u (Set.range Z.b)) A' →
    (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))) → (A'.Sg : Set Ω) ⊆ R₀.R →
  ∀ zR : R₀.R, (zR : Ω) = z₁ →
    (∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π') ∧
    (‖z₁‖₊ < A.cap → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ π, IsInUnitBall (normValuation Ω) R₀.R R₀.x π → ∀ c : Ω, ‖c‖ = 1 →
      (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧
        IsFlowTranslate k Ω A' zR c (insert Y.u (Set.range Z.b)) π π')
end

section
variable (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def ExistsToricRefinementRingConditions : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], IsLargeHahnField k Ω →
  ∀ (L : IntermediateField k Ω) (C : ValuationChart (normValuation Ω) L) (m : ℕ) (Ax : Fin m → FormalFlow L) (z : Fin m → Ω) (Z : Set Ω)
    (β : Fin m → Prop), (∀ i, (Ax i).IsAffineOver κg) →
    (∀ i, ((Ax i).Sg : Set Ω) ⊆ C.R) → (∀ i, z i ∈ C.R ∧ z i ≠ 0 ∧ ‖z i‖ < 1 ∧ C.IsMonomial (z i)) →
    (∀ i, ∃ A₀ : Subalgebra k Ω, IsAffineModel κg (normValuation Ω) L A₀ ∧ (A₀ : Set Ω) ⊆ (Ax i).Sg ∧ C.HasMonomialDenominators A₀) →
    (∀ i, ∀ y ∈ Z, ∃ f : L, (f : Ω) = y ∧ (Ax i).τ f = PowerSeries.C f ∧ y ∈ C.R) →
    (∀ i (zR : C.R), (zR : Ω) = z i → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Z π π') →
    (∀ i, β i → ∃ S : Finset Ω, (∀ s ∈ S, ‖s‖ ≤ 1) ∧ ∀ (zR : C.R), (zR : Ω) = z i → ∀ π, IsInUnitBall (normValuation Ω) C.R C.x π →
      ∀ c : Ω, ‖c‖ = 1 → (∀ s ∈ S, ‖c - s‖ = 1) → ¬ ∃ π', IsInUnitBall (normValuation Ω) C.R C.x π' ∧ IsFlowTranslate k Ω (Ax i) zR c Z π π') →
    ∃ C' : ValuationChart (normValuation Ω) L, Relation.ReflTransGen IsToricRefinement C C' ∧
      ∀ i, ScaledCoeffsIntegral (Ax i) C' (z i) ∧ (β i → ExistsScaledCoeffUnit (Ax i) C' (z i))

def ToricRefinementPreservesChart : Prop := ∀ κg : Subfield Ω, ∀ [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω], (∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) →
  ∀ (L : IntermediateField k Ω) (C C' : ValuationChart (normValuation Ω) L), Relation.ReflTransGen IsToricRefinement C C' →
    (∀ B : Subalgebra k Ω, C.HasMonomialDenominators B → C'.HasMonomialDenominators B) ∧ (∀ ψ, C.IsAdaptedMonomial ψ → C'.IsAdaptedMonomial ψ) ∧
    (∀ (N : ℕ) (a : Fin N → Ω) (g : Ω ≃ₐ[k] Ω), IsGaussTuple (normValuation Ω) L.val a 1 → (∀ y, ‖g y‖ = ‖y‖) → (∀ i, g (a i) = a i) →
      C.IsCenterOfFiniteType κg → IsUniformlyNearId κg g → IsStableAt κg C a g → IsStableAt κg C' a g) ∧
    ∀ (A : FormalFlow L) (z : Ω), z ∈ C.R → ‖z‖ < 1 → ScaledCoeffsIntegral A C z → ScaledCoeffsIntegral A C' z ∧ (ExistsScaledCoeffUnit A C z → ExistsScaledCoeffUnit A C' z)
end

end PushedRefinement
end Desingularization.LogResolution.PushedBall
