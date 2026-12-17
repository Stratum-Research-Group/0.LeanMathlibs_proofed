import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

open scoped NNReal Topology
open Polynomial Filter

universe u

namespace Foliation.Curves.Local.Derivations

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]
variable (K : IntermediateField k Ω) (F : MonomialFrame K)

def IsStandardSetup : Prop := CharZero k ∧ IsUltrametricDist Ω ∧ IsCompletedAlgClosureSetup K

def IsStandardFramedSetup : Prop := IsStandardSetup K ∧ F.IsMonomialFrame

def ValueGroupAndRankBounds : Prop :=
  (∀ h : Ω, h ≠ 0 → addValReal h ∈ divisibleValueGroup K) ∧
  (∀ γ ∈ divisibleValueGroup K, ∃ a ∈ algClosureInCompletion K, a ≠ 0 ∧ addValReal a = γ) ∧
  1 ≤ F.valueRank ∧ ((F.valueRank + F.residueTrdeg : ℕ) : Cardinal) ≤ Algebra.trdeg k K

def TowerFieldsBasicFacts : Prop :=
  (∀ γ ∈ divisibleValueGroup K, F.valuePow γ ∈ frameFieldAlgClosure F) ∧ residueCoordAlgClosure F ≤ frameFieldAlgClosure F ∧ frameFieldAlgClosure F ≤ algClosureInCompletion K ∧
  (∀ T : BlockTower Ω, T.IsBlockTower F → ∀ j j', j ≤ j' → T.stageField F j ≤ T.stageField F j' ∧ T.stageField F j' ≤ algClosureInCompletion K) ∧
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ p : T.Index,
    c.center p ∈ T.stageField F p.1 ∧ c.normalizedCoord p ∈ T.stageField F (p.1.val + 1) ∧ c.normalizedCoord p ∈ T.stageField F T.numBlocks

open Classical in

def MonomialExpansionFacts : Prop :=
  (∀ c ∈ residueCoordAlgClosure F, c ≠ 0 → ‖c‖ = 1) ∧
  (∀ a : Ω, ‖a‖ ≤ 1 → ∃ c ∈ residueCoordAlgClosure F, ‖a - c‖ < 1) ∧
  (∀ (s : Finset ℝ) (cf : ℝ → Ω), (∀ γ ∈ s, γ ∈ divisibleValueGroup K ∧ cf γ ∈ residueCoordAlgClosure F) →
      addVal (∑ γ ∈ s, cf γ * F.valuePow γ) = ⨅ γ ∈ s.filter (fun γ => cf γ ≠ 0), ((γ : ℝ) : EReal)) ∧
  AlgebraicIndependent k (Sum.elim F.valueCoord F.residueCoord) ∧
  (∀ h : Ω, h ≠ 0 → ∃! p : Ω × Ω, p.1 ∈ residueCoordAlgClosure F ∧ p.1 ≠ 0 ∧ 0 < addVal p.2 ∧
      h = p.1 * F.valuePow (addValReal h) * (1 + p.2)) ∧
  (∀ σ ∈ decompositionGroup K, (∀ γ ∈ divisibleValueGroup K, ∀ a : algClosureInCompletion K, (a : Ω) = F.valuePow γ →
      ∃ ζ : Ω, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) ∧ ((σ a : algClosureInCompletion K) : Ω) = ζ * F.valuePow γ) ∧
    (∀ j, ∀ a : algClosureInCompletion K, (a : Ω) = F.residueCoord j → σ a = a) ∧
    (∀ a : algClosureInCompletion K, (a : Ω) ∈ residueCoordAlgClosure F → ((σ a : algClosureInCompletion K) : Ω) ∈ residueCoordAlgClosure F))

def HenselisationFixedFieldAveraging : Prop :=
  henselizationField K ⊆ completionIn K ∧ fixedByDecompositionGroup K = completionIn K ∧
  ∀ a : algClosureInCompletion K, ∃ O : Finset Ω, (↑O : Set Ω) = {b | ∃ σ ∈ decompositionGroup K, ((σ a : algClosureInCompletion K) : Ω) = b} ∧
    (O.card : Ω)⁻¹ * (∑ b ∈ O, b) ∈ henselizationField K ∧
    ∀ h ∈ fixedByDecompositionGroup K, addVal (h - a) ≤ addVal (h - (O.card : Ω)⁻¹ * ∑ b ∈ O, b)

def BreadthNotAttainedAndApproximation : Prop :=
  (∀ L : IntermediateField k Ω, IsBaseField F L → ∀ h : Ω, h ∉ L → ∀ a ∈ L,
      addVal (h - a) < breadth L h) ∧
  (∀ L L' : IntermediateField k Ω, IsBaseField F L → L' ≤ K → L = relAlgClosure L' → ∀ h ∈ completionIn K,
      ∀ a ∈ L, ∃ a' ∈ L, a' ∈ henselizationField K ∧ addVal (h - a) ≤ addVal (h - a'))

def BlockRingHenselisationAndEvaluation : Prop :=
  ∀ (L : IntermediateField k Ω), IsBaseField F L → ∀ {q : ℕ} (y : Fin q → Ω), IsBreadthBlock K L y →
  ∀ d : BlockData Ω q, IsBlockData K L y d →
    AlgebraicIndependent L (d.normalizedCoord F y) ∧
    (∀ s ∈ Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y)), ‖s‖ ≤ 1) ∧
    IsHenselizationOf (Algebra.adjoin k (normLeOneIn L ∪ Set.range (d.normalizedCoord F y))) (blockHenselization F L y d) ∧
    (blockHenselization F L y d : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin L (Set.range y)) ∧
    IsLocalEvaluation (blockHenselization F L y d) (normLeOneIn L) (Set.range (d.normalizedCoord F y)) (blockEvaluation F L y d) ∧
    ∀ f, IsLocalEvaluation (blockHenselization F L y d) (normLeOneIn L) (Set.range (d.normalizedCoord F y)) f → ∀ a ∈ blockHenselization F L y d, f a = blockEvaluation F L y d a

def FiniteSetInBlockRingOfFine : Prop :=
  ∀ (L : IntermediateField k Ω), IsBaseField F L → ∀ {q : ℕ} (y : Fin q → Ω), IsBreadthBlock K L y →
  ∀ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn (relAlgClosureAdjoin L (Set.range y)) →
    ∃ g0 : ℝ, 0 < g0 ∧ ∃ rho0 : ℝ, ∀ d : BlockData Ω q, IsBlockData K L y d → IsFineForThresholds L y d g0 rho0 →
      (↑S : Set Ω) ⊆ blockHenselization F L y d

def BlockRingHenselisationOverHenselianBase : Prop :=
  ∀ (L : IntermediateField k Ω), IsBaseField F L → ∀ {q : ℕ} (y : Fin q → Ω), IsBreadthBlock K L y →
  ∀ d : BlockData Ω q, IsBlockData K L y d →
    (∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn L → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
      henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)) ≤ blockHenselization F L y d ∧
      IsHenselizationOf (Algebra.adjoin k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)))
        (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) ∧
      IsLocalEvaluation (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) (B : Set Ω) (Set.range (d.normalizedCoord F y))
        (blockEvaluation F L y d) ∧
      ∀ f, IsLocalEvaluation (henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))) (B : Set Ω)
        (Set.range (d.normalizedCoord F y)) f →
        ∀ a ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y)), f a = blockEvaluation F L y d a) ∧
    ∀ h ∈ blockHenselization F L y d, ∃ S : Finset Ω, (↑S : Set Ω) ⊆ normLeOneIn L ∧
      ∀ B : Subalgebra k Ω, (B : Set Ω) ⊆ normLeOneIn L → IsDominatedHenselianSubring B → IsIntegrallyClosed B →
        (↑S : Set Ω) ⊆ B → h ∈ henselizationIn k ((B : Set Ω) ∪ Set.range (d.normalizedCoord F y))

def ExistsBaseWithRequirements : Prop :=
  ∀ (S : Finset Ω) (E Ep : Finset ℝ) (cs : Finset Ω),
    (↑S : Set Ω) ⊆ normLeOneIn (frameFieldAlgClosure F) → (∀ e ∈ E, e ∈ divisibleValueGroup K) → (∀ e ∈ Ep, e ∈ divisibleValueGroup K ∧ 0 < e) →
    (↑cs : Set Ω) ⊆ residueCoordAlgClosure F →
    ∃ b : BaseChart F, b.IsBaseChart ∧ (↑S : Set Ω) ⊆ b.baseRing ∧ (∀ e ∈ E, e ∈ b.lattice) ∧
      (∀ e ∈ Ep, F.valuePow e ∈ normLtOneInSubalgebra b.baseRing) ∧ (↑cs : Set Ω) ⊆ b.residueField

def ChartRingsRegularHenselisation : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
    (∀ j : Fin T.numBlocks, c.stageRing (j.val + 1) ≤ blockHenselization F (T.stageField F j) (T.generator j) (c.blockData j)) ∧
    ∀ j ≤ T.numBlocks,
      (c.stageRing j : Set Ω) ⊆ normLeOneIn (T.stageField F j) ∧ IsDominatedHenselianSubring (c.stageRing j) ∧
      IsHenselizationOf (Algebra.adjoin k ((c.residueField : Set Ω) ∪ Set.range c.monomial ∪
          {v | ∃ p : T.Index, p.1.val < j ∧ c.normalizedCoord p = v})) (c.stageRing j) ∧
      IsNoetherianRing (c.stageRing j) ∧ IsLocalRing (c.stageRing j) ∧ IsRegularLocalRing (c.stageRing j) ∧
      IsIntegrallyClosed (c.stageRing j) ∧
      (∀ s : c.stageRing j, ‖(s : Ω)‖ < 1 ↔ s ∈ Ideal.span {s' : c.stageRing j | (∃ i, (s' : Ω) = c.monomial i) ∨
          ∃ p : T.Index, p.1.val < j ∧ (s' : Ω) = c.normalizedCoord p}) ∧
      ringKrullDim (c.stageRing j) = ((F.valueRank + Fintype.card {p : T.Index // p.1.val < j} : ℕ) : WithBot ℕ∞) ∧
      (c.residueField : Set Ω) ⊆ c.stageRing j ∧ (∀ h ∈ c.stageRing j, ∃ κ ∈ c.residueField, ‖h - κ‖ < 1) ∧
      (∀ a ∈ T.stageField F j, IsAlgebraic (c.stageRing j) a) ∧
      ∀ p : T.Index, p.1.val < j → ∃ s ∈ c.stageRing j, ∃ s' ∈ c.stageRing j, s' ≠ 0 ∧ T.elemAt p = s / s'

def BaseMonomialMembership : Prop :=
  ∀ b : BaseChart F, b.IsBaseChart → ∀ γ ∈ divisibleValueGroup K,
    (F.valuePow γ ∈ b.baseRing ↔ γ ∈ AddSubmonoid.closure (Set.range b.exponent)) ∧
    (F.valuePow γ ∈ normLtOneInSubalgebra b.baseRing ↔ γ ∈ AddSubmonoid.closure (Set.range b.exponent) ∧ γ ≠ 0)

def ChartMonomialDivisibilityIff : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ N N' : ℝ, N ∈ c.lattice → N' ∈ c.lattice →
    ((∀ h : Ω, F.valuePow (-N) * h ∈ c.stageRing T.numBlocks → F.valuePow (-N') * h ∈ c.stageRing T.numBlocks) ↔ c.MonomialGe N N')

def ExistsChartWithRequirements : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F →
  ∀ (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω) (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ)
    (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω)
    (Adm : (b : Fin T.numBlocks) → (T.Index → Ω × ℝ) → Set (BlockData Ω (T.blockLen b))),
    (∀ j, DependsOnlyAbove j (Req j) ∧ DependsOnlyAbove j (E j) ∧ DependsOnlyAbove j (Ep j) ∧ DependsOnlyAbove j (cs j)) →
    (∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j)) →
    (∀ j d, ∀ e ∈ E j d, e ∈ divisibleValueGroup K) →
    (∀ j d, ∀ e ∈ Ep j d, e ∈ divisibleValueGroup K ∧ 0 < e) →
    (∀ j d, (↑(cs j d) : Set Ω) ⊆ residueCoordAlgClosure F) →
    (∀ b : Fin T.numBlocks, DependsOnlyAbove (b.val + 1) (Adm b)) →
    (∀ b d, ∀ db ∈ Adm b d, IsBlockData K (T.stageField F b) (T.generator b) db) →
    (∀ b d (g0 rho0 : ℝ), 0 < g0 → ∃ db ∈ Adm b d, IsFineForThresholds (T.stageField F b) (T.generator b) db g0 rho0) →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ (∀ b : Fin T.numBlocks, c.blockData b ∈ Adm b c.dataPairs) ∧
      ∀ j ≤ T.numBlocks, (↑(Req j c.dataPairs) : Set Ω) ⊆ c.stageRing j ∧ (∀ e ∈ E j c.dataPairs, e ∈ c.lattice) ∧
        (∀ e ∈ Ep j c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧ (↑(cs j c.dataPairs) : Set Ω) ⊆ c.residueField

def ExistsChartSmallEtaWithRequirements : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ ε : ℝ, 0 < ε →
  ∀ (Req : ℕ → (T.Index → Ω × ℝ) → Finset Ω) (E Ep : ℕ → (T.Index → Ω × ℝ) → Finset ℝ)
    (cs : ℕ → (T.Index → Ω × ℝ) → Finset Ω),
    (∀ j, DependsOnlyAbove j (Req j) ∧ DependsOnlyAbove j (E j) ∧ DependsOnlyAbove j (Ep j) ∧ DependsOnlyAbove j (cs j)) →
    (∀ j d, (↑(Req j d) : Set Ω) ⊆ normLeOneIn (T.stageField F j)) →
    (∀ j d, ∀ e ∈ E j d, e ∈ divisibleValueGroup K) →
    (∀ j d, ∀ e ∈ Ep j d, e ∈ divisibleValueGroup K ∧ 0 < e) →
    (∀ j d, (↑(cs j d) : Set Ω) ⊆ residueCoordAlgClosure F) →
    ∃ c : TowerChart F T, c.IsTowerChart ∧ c.totalGap < ((ε : ℝ) : EReal) ∧
      ∀ j ≤ T.numBlocks, (↑(Req j c.dataPairs) : Set Ω) ⊆ c.stageRing j ∧ (∀ e ∈ E j c.dataPairs, e ∈ c.lattice) ∧
        (∀ e ∈ Ep j c.dataPairs, F.valuePow e ∈ normLtOneInSubalgebra (c.stageRing 0)) ∧ (↑(cs j c.dataPairs) : Set Ω) ⊆ c.residueField

def ChartEvaluationProperties : Prop :=
  (∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
    (∀ j : Fin T.numBlocks,
      IsLocalEvaluation (c.stageRing (j.val + 1)) (c.stageRing j) (Set.range fun t => c.normalizedCoord ⟨j, t⟩) (c.evalLevel j) ∧
      (∀ a ∈ c.stageRing (j.val + 1), c.evalLevel j a = blockEvaluation F (T.stageField F j) (T.generator j) (c.blockData j) a) ∧
      (∀ h : Ω, ∀ C ∈ c.lattice, F.valuePow C * h ∈ c.stageRing (j.val + 1) →
        c.evalLevel j h = F.valuePow (-C) * c.evalLevel j (F.valuePow C * h)) ∧
      (∀ h ∈ c.ringLocalizedMonomial (j.val + 1), c.evalLevel j h ∈ c.ringLocalizedMonomial j)) ∧
    (∀ j ≤ T.numBlocks, (c.stageRing T.numBlocks : Set Ω) ∩ T.stageField F j = c.stageRing j)) ∧
  ∀ (L : IntermediateField k Ω), IsBaseField F L → ∀ {q : ℕ} (y : Fin q → Ω), IsBreadthBlock K L y →
  ∀ h ∈ relAlgClosureAdjoin L (Set.range y), ∀ C : ℝ, C ∈ divisibleValueGroup K → 0 ≤ C → (h ≠ 0 → -addValReal h ≤ C) →
    ∃ g0 : ℝ, 0 < g0 ∧ ∃ rho0 : ℝ, ∀ d : BlockData Ω q, IsBlockData K L y d → IsFineForThresholds L y d g0 rho0 →
      F.valuePow C * h ∈ blockHenselization F L y d ∧
      F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h) ∈ L ∧
      ((-C : ℝ) : EReal) ≤ addVal (F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h)) ∧
      ∀ C' : ℝ, C' ∈ divisibleValueGroup K → 0 ≤ C' → F.valuePow C' * h ∈ blockHenselization F L y d →
        F.valuePow (-C') * blockEvaluation F L y d (F.valuePow C' * h) = F.valuePow (-C) * blockEvaluation F L y d (F.valuePow C * h)

def ChartDerivationLatticeBasis : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
    (∀ e, ∃! θ, c.IsBasisDerivation e θ) ∧ (∀ e, c.basisDerivation e ∈ c.logDerivations) ∧
    (∀ θ ∈ c.logDerivations, ∃ g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, (∀ e, (g e : Ω) ∈ c.stageRing T.numBlocks) ∧
      θ = ∑ e, g e • c.basisDerivation e) ∧
    (∀ g : (Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index) → T.stageField F T.numBlocks, (∀ e, (g e : Ω) ∈ c.stageRing T.numBlocks) →
      ∑ e, g e • c.basisDerivation e ∈ c.logDerivations) ∧
    LinearIndependent (T.stageField F T.numBlocks) c.basisDerivation ∧ Submodule.span (T.stageField F T.numBlocks) (Set.range c.basisDerivation) = ⊤ ∧
    (∀ θ θ' : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → θ s = θ' s) → θ = θ') ∧
    ∀ V : Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks),
      (∀ (i : Fin F.valueRank) (s : c.stageRing T.numBlocks), (s : Ω) = c.monomial i → ∃ g ∈ c.stageRing T.numBlocks, ((V s : c.stageRing T.numBlocks) : Ω) = c.monomial i * g) →
      ∃ θ ∈ c.logDerivations, ∀ (s : T.stageField F T.numBlocks) (s' : c.stageRing T.numBlocks), (s : Ω) = s' →
        ((θ s : T.stageField F T.numBlocks) : Ω) = ((V s' : c.stageRing T.numBlocks) : Ω)

def ChartTaylorEstimate : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
  ∀ j < T.numBlocks, ∀ N ∈ c.lattice, ∀ h : T.stageField F T.numBlocks, (h : Ω) ∈ c.ringLocalizedMonomial T.numBlocks →
    (∀ p : T.Index, j ≤ p.1.val →
      F.valuePow (-N) * ((c.basisDerivation (.inr (.inr p)) h : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) →
    c.evalFrom j h ∈ c.ringLocalizedMonomial j ∧ F.valuePow (-N) * ((h : Ω) - c.evalFrom j h) ∈ c.stageRing T.numBlocks

def ChartGoodPerturbationInvariance : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
  ∀ V ∈ c.logDerivations, (∀ (n : ℕ) (g : Fin n → T.stageField F T.numBlocks) (W : Fin n → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks)),
      (∀ i, W i ∈ c.logDerivations ∧ ∃ γ ∈ c.lattice, (g i : Ω) = F.valuePow γ ∧ (g i : Ω) ∈ normLtOneInSubalgebra (c.stageRing T.numBlocks)) →
      (c.IsGoodDerivation V ↔ c.IsGoodDerivation (V + ∑ i, g i • W i))) ∧
    ∀ e : T.stageField F T.numBlocks, (e : Ω) ∈ c.stageRing T.numBlocks → ‖(e : Ω)‖ = 1 → (c.IsGoodDerivation V ↔ c.IsGoodDerivation (e • V))

def ChartGoodAndLambdaIffRestriction : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
  ∀ [IsLocalRing (c.stageRing T.numBlocks)] (θ : Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks))
    (V : Derivation k (c.stageRing T.numBlocks) (c.stageRing T.numBlocks)),
    (∀ (s : c.stageRing T.numBlocks) (s' : T.stageField F T.numBlocks), (s : Ω) = s' →
      ((V s : c.stageRing T.numBlocks) : Ω) = ((θ s' : T.stageField F T.numBlocks) : Ω)) →
    (Statement.RankOne.IsLogCanonical k V ↔ c.IsGoodDerivation θ) ∧
    ∀ x : Fin F.valueRank → c.stageRing T.numBlocks, (∀ i, (x i : Ω) = c.monomial i) →
      (Statement.RankOne.IsLogarithmicAlong k x V ↔ θ ∈ c.logDerivations)

open Classical in

def ChartLatticeComparison : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ c0 c : TowerChart F T, c0.IsTowerChart → c.IsTowerChart →
    (∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) → c0.lattice ≤ c.lattice → c0.residueField ≤ c.residueField →
    (∀ p, c0.radius p ≤ c.radius p) ∧ 0 ≤ ∑ p, (c.radius p - c0.radius p) ∧
    (((∑ p, (c.radius p - c0.radius p) : ℝ)) : EReal) ≤ c0.totalGap ∧
    F.valuePow (∑ p, (c.radius p - c0.radius p)) ∈ c.stageRing T.numBlocks ∧
    (∃ s : T.stageField F T.numBlocks, (s : Ω) = F.valuePow (∑ p, (c.radius p - c0.radius p)) ∧ ∀ e, s • c0.basisDerivation e ∈ c.logDerivations) ∧
    ∀ j ≤ T.numBlocks, ∃ s : T.stageField F T.numBlocks,
      (s : Ω) = F.valuePow (∑ p ∈ Finset.univ.filter (fun p : T.Index => j ≤ p.1.val), (c.radius p - c0.radius p)) ∧
      ∀ p : T.Index, j ≤ p.1.val → ∃ g : T.Index → T.stageField F T.numBlocks, (∀ p', (g p' : Ω) ∈ c.stageRing T.numBlocks) ∧
        (∀ p', p'.1.val < j → g p' = 0) ∧
        s • c0.basisDerivation (.inr (.inr p)) = ∑ p', g p' • c.basisDerivation (.inr (.inr p'))

def ChartDerivationsMonomialAndBounded : Prop :=
  (∀ (T : BlockTower Ω), T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ h : T.stageField F T.numBlocks, h ≠ 0 →
    c.IsMonomialTimesUnit T.numBlocks (addValReal (h : Ω)) h → ∀ θ ∈ c.logDerivations, ∃ g ∈ c.stageRing T.numBlocks, ((θ h : T.stageField F T.numBlocks) : Ω) = h * g) ∧
  (∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ c0 : TowerChart F T, c0.IsTowerChart → ∀ e,
    -c0.totalGap ≤ derivationOrderOn (T.stageField F T.numBlocks) (fun h => ((c0.basisDerivation e h : T.stageField F T.numBlocks) : Ω))) ∧
  (∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ θ : Derivation k (T.stageField F T.numBlocks) Ω,
    ⊥ < derivationOrderOn (T.stageField F T.numBlocks) (fun h => θ h))

def MaxThickTowerDerivationStructure : Prop :=
  (∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ T.numBlocks ≤ T'.numBlocks ∧
    (∀ (j : Fin T'.numBlocks) (hj : j.val < T.numBlocks), T'.blockLen j = T.blockLen ⟨j, hj⟩ ∧
      ∀ (t : Fin (T'.blockLen j)) (t' : Fin (T.blockLen ⟨j, hj⟩)), t.val = t'.val → T'.generator j t = T.generator ⟨j, hj⟩ t') ∧
    ∀ j : Fin T'.numBlocks, T.numBlocks ≤ j.val → T'.blockLen j = 1 ∧ ∀ t, T'.generator j t ∈ K) ∧
  (∀ T : BlockTower Ω, T.IsMaximalThick F → Dense ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω)) ∧
  (∀ T : BlockTower Ω, T.IsMaximalThick F →
    (∀ θ0 : Derivation k (T.stageField F T.numBlocks) Ω, ∃! θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧
      ∀ a : T.stageField F T.numBlocks, θ a = θ0 a) ∧
    ∀ θ ∈ boundedDerivations k Ω, derivationOrder θ = derivationOrderOn (T.stageField F T.numBlocks) (fun a => θ a)) ∧
  (∀ T : BlockTower Ω, T.IsMaximalThick F →
    FiniteDimensional Ω (boundedDerivations k Ω) ∧ Module.finrank Ω (boundedDerivations k Ω) = F.valueRank + F.residueTrdeg + T.numElems) ∧
  (∀ T T' : BlockTower Ω, T.IsBlockTower F → T.IsThick F → T'.IsMaximalThick F → ∀ j ≤ T.numBlocks,
    FiniteDimensional Ω (boundedDerivationsKilling (T.stageField F j)) ∧
    Module.finrank Ω (boundedDerivationsKilling (T.stageField F j)) + Fintype.card {p : T.Index // p.1.val < j} = T'.numElems) ∧
  (∀ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ↔ IsBoundedDerivation θ) ∧
  (∀ (θ : Derivation k Ω Ω) (h : Ω), h ≠ 0 → derivationOrder (h • θ) = addVal h + derivationOrder θ) ∧
  (∀ θ θ' : Derivation k Ω Ω, min (derivationOrder θ) (derivationOrder θ') ≤ derivationOrder (θ + θ')) ∧
  (∀ θ θ' : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω → θ' ∈ boundedDerivations k Ω →
    ⁅θ, θ'⁆ ∈ boundedDerivations k Ω ∧ derivationOrder θ + derivationOrder θ' ≤ derivationOrder ⁅θ, θ'⁆)

def FormValuationIsUltrametric : Prop :=
  ∀ L : IntermediateField k Ω, IsThickTowerMember F L →
    (∀ (h : Ω) (ω : BoundedDifferentials L), differentialVal L (h • ω) = addVal h + differentialVal L ω) ∧
    ∀ ω ω' : BoundedDifferentials L, min (differentialVal L ω) (differentialVal L ω') ≤ differentialVal L (ω + ω') ∧
      (differentialVal L ω ≠ differentialVal L ω' → differentialVal L (ω + ω') = min (differentialVal L ω) (differentialVal L ω'))

def ExistsMaxThickTower : Prop :=
  (∀ L : IntermediateField k Ω, IsThickTowerMember F L →
    ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ ∃ j ≤ T'.numBlocks, T'.stageField F j = L) ∧
  (∀ L : IntermediateField k Ω, IsThickTowerMember F L → ∀ h ∈ algClosureInCompletion K, breadth L h ≠ ⊤ →
    ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ ∃ j : Fin T'.numBlocks, T'.stageField F j = L ∧ T'.blockLen j = 1 ∧ ∀ t, T'.generator j t = h) ∧
  (∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ j j', j ≤ j' → j' ≤ T.numBlocks →
    ∃ T' : BlockTower Ω, T'.IsMaximalThick F ∧ ∃ i ≤ T'.numBlocks, ∃ i' ≤ T'.numBlocks, i ≤ i' ∧
      T'.stageField F i = T.stageField F j ∧ T'.stageField F i' = T.stageField F j')

def ThickTowerDerivationDualBasis : Prop :=
  ∀ (T : BlockTower Ω), T.IsMaximalThick F → ∀ c : TowerChart F T, c.IsTowerChart → ∀ j ≤ T.numBlocks,
    ∃ θ : {p : T.Index // j ≤ p.1.val} → boundedDerivationsKilling (T.stageField F j),
      (∀ p (a : T.stageField F T.numBlocks), (θ p : Derivation k Ω Ω) a = ((c.basisDerivation (.inr (.inr p.1)) a : T.stageField F T.numBlocks) : Ω)) ∧
      LinearIndependent Ω θ ∧ Submodule.span Ω (Set.range θ) = ⊤ ∧
      (∀ p p', boundedDifferential (T.stageField F j) (c.normalizedCoord p.1) (θ p') = if p = p' then 1 else 0) ∧
      ∀ ω : BoundedDifferentials (T.stageField F j),
        (⨅ p, addVal (ω (θ p))) ≤ differentialVal (T.stageField F j) ω ∧ differentialVal (T.stageField F j) ω ≤ (⨅ p, addVal (ω (θ p))) + c.totalGap

def FormValuationOfDifferentialEqBreadth : Prop := ∀ L : IntermediateField k Ω, IsThickTowerMember F L → ∀ h : Ω, differentialVal L (boundedDifferential L h) = breadth L h

def FormRestrictionSurjectiveKernelValuation : Prop :=
  ∀ (T : BlockTower Ω), T.IsBlockTower F → T.IsThick F → ∀ j j', j ≤ j' → j' ≤ T.numBlocks →
    ∃ hle : boundedDerivationsKilling (T.stageField F j') ≤ boundedDerivationsKilling (T.stageField F j),
      Function.Surjective (Submodule.inclusion hle).dualMap ∧
      LinearMap.ker (Submodule.inclusion hle).dualMap =
        Submodule.span Ω (boundedDifferential (T.stageField F j) '' (T.stageField F j' : Set Ω)) ∧
      ∀ ω' : BoundedDifferentials (T.stageField F j'), differentialVal (T.stageField F j') ω' =
        ⨆ (ω : BoundedDifferentials (T.stageField F j)) (_ : (Submodule.inclusion hle).dualMap ω = ω'), differentialVal (T.stageField F j) ω

def LieDerivativeOnForms : Prop :=
  ∀ L : IntermediateField k Ω, IsThickTowerMember F L → ∀ D' : Derivation k Ω Ω, D' ∈ boundedDerivations k Ω →
    (∀ a ∈ L, D' a ∈ L) →
    (∀ θ ∈ boundedDerivationsKilling L, ⁅D', θ⁆ ∈ boundedDerivationsKilling L) ∧
    ∃ Lie : BoundedDifferentials L → BoundedDifferentials L,
      (∀ (ω : BoundedDifferentials L) (θ : boundedDerivationsKilling L) (hθ : ⁅D', (θ : Derivation k Ω Ω)⁆ ∈ boundedDerivationsKilling L),
        Lie ω θ = D' (ω θ) - ω ⟨⁅D', (θ : Derivation k Ω Ω)⁆, hθ⟩) ∧
      (∀ g h : Ω, Lie (g • boundedDifferential L h) = D' g • boundedDifferential L h + g • boundedDifferential L (D' h)) ∧
      (∀ ω ω', Lie (ω + ω') = Lie ω + Lie ω') ∧
      (∀ (g : Ω) ω, Lie (g • ω) = D' g • ω + g • Lie ω) ∧
      ∀ ω, differentialVal L ω + derivationOrder D' ≤ differentialVal L (Lie ω)

def FormsOrthogonalOfGradedIndependent : Prop :=
  ∀ L : IntermediateField k Ω, IsThickTowerMember F L → ∀ (s : ℕ) (ω : Fin s → BoundedDifferentials L), (∀ t, ω t ≠ 0) →
    IsGradedIndependent L ω →
    (∀ h : Fin s → Ω, differentialVal L (∑ t, h t • ω t) = ⨅ t, (addVal (h t) + differentialVal L (ω t))) ∧
    LinearIndependent Ω ω ∧ s ≤ Module.finrank Ω (BoundedDifferentials L)

def HenselizationInIsHenselizationOfNormal : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → IsIntegrallyClosed S →
    IsHenselizationOf S (henselizationIn k (S : Set Ω))

def HenselizationInNormalForm : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → IsIntegrallyClosed S →
  ∀ h ∈ henselizationIn k (S : Set Ω), ∃ (P Q G : Polynomial Ω) (η : Ω),
    (∀ i, (∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ P.coeff i = a / s) ∧
      (∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ Q.coeff i = a / s) ∧
      (∃ a ∈ S, ∃ s ∈ S, ‖s‖ = 1 ∧ G.coeff i = a / s)) ∧
    G.Monic ∧ ‖G.coeff 0‖ < 1 ∧ ‖G.coeff 1‖ = 1 ∧ G.IsRoot η ∧ ‖η‖ < 1 ∧
    ‖Q.eval η‖ = 1 ∧ h = P.eval η / Q.eval η

def HenselizationInIsAlgebraic : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) →
    ∀ h ∈ henselizationIn k (S : Set Ω), IsAlgebraic S h

def HenselizationInIntegrallyClosed : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → IsIntegrallyClosed S →
    IsIntegrallyClosed (henselizationIn k (S : Set Ω))

def HenselizationInPolynomialRegularLocal : Prop :=
  IsStandardSetup K → ∀ (κ : IntermediateField k Ω) (n : ℕ) (z : Fin n → Ω), (∀ c ∈ κ, c ≠ 0 → ‖c‖ = 1) →
    AlgebraicIndependent κ z → (∀ i, ‖z i‖ < 1) →
    IsNoetherianRing (henselizationIn k ((κ : Set Ω) ∪ Set.range z)) ∧
    IsLocalRing (henselizationIn k ((κ : Set Ω) ∪ Set.range z)) ∧
    IsRegularLocalRing (henselizationIn k ((κ : Set Ω) ∪ Set.range z)) ∧
    (∀ s : henselizationIn k ((κ : Set Ω) ∪ Set.range z), ‖(s : Ω)‖ < 1 ↔
      s ∈ Ideal.span {s' : henselizationIn k ((κ : Set Ω) ∪ Set.range z) | ∃ i, (s' : Ω) = z i}) ∧
    ringKrullDim (henselizationIn k ((κ : Set Ω) ∪ Set.range z)) = ((n : ℕ) : WithBot ℕ∞) ∧
    IsIntegrallyClosed (henselizationIn k ((κ : Set Ω) ∪ Set.range z)) ∧
    ∀ h ∈ henselizationIn k ((κ : Set Ω) ∪ Set.range z), ∃ c ∈ κ, ‖h - c‖ < 1

def HenselizationInUnionAbsorbs : Prop :=
  IsStandardSetup K → ∀ S U : Set Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → (∀ v ∈ U, ‖v‖ < 1) →
    henselizationIn k ((henselizationIn k S : Set Ω) ∪ U) = henselizationIn k (S ∪ U)

def DerivationPreservesHenselizationIn : Prop :=
  IsStandardSetup K → ∀ S : Subalgebra k Ω, (∀ s ∈ S, ‖s‖ ≤ 1) → IsIntegrallyClosed S →
  ∀ (L : IntermediateField k Ω) (θ : Derivation k L L), (henselizationIn k (S : Set Ω) : Set Ω) ⊆ L →
    (∀ s : L, (s : Ω) ∈ S → ((θ s : L) : Ω) ∈ henselizationIn k (S : Set Ω)) →
    ∀ s : L, (s : Ω) ∈ henselizationIn k (S : Set Ω) → ((θ s : L) : Ω) ∈ henselizationIn k (S : Set Ω)

def IntegersOfAlgClosureEqHenselizationIn : Prop :=
  IsStandardSetup K → ∀ F' : IntermediateField k Ω,
    (∀ a ∈ F', a ≠ 0 → ∀ n : ℕ, 0 < n → ∃ b ∈ F', b ≠ 0 ∧ (n : ℝ) * addValReal b = addValReal a) →
    (∀ P : Polynomial Ω, P.Monic → 0 < P.natDegree → (∀ i, P.coeff i ∈ normLeOneIn F') →
      ∃ b ∈ normLeOneIn F', ‖P.eval b‖ < 1) →
    normLeOneIn (relAlgClosure F') = (henselizationIn k (normLeOneIn F') : Set Ω)

def AddValBasicProperties : Prop := IsUltrametricDist Ω →
  (∀ a : Ω, addVal a = ⊤ ↔ a = 0) ∧ (∀ a : Ω, addVal a ≠ ⊥) ∧
  (∀ a : Ω, a ≠ 0 → addVal a = ((addValReal a : ℝ) : EReal)) ∧
  (∀ a b : Ω, addVal (a * b) = addVal a + addVal b) ∧ (∀ a b : Ω, min (addVal a) (addVal b) ≤ addVal (a + b)) ∧
  (∀ a : Ω, addVal (-a) = addVal a) ∧ (∀ a : Ω, a ≠ 0 → addVal a⁻¹ = - addVal a) ∧
  (∀ (a : Ω) (c : ℝ), ((c : ℝ) : EReal) ≤ addVal a ↔ ‖a‖ ≤ Real.exp (-c)) ∧
  (∀ (a : Ω) (c : ℝ), ((c : ℝ) : EReal) < addVal a ↔ ‖a‖ < Real.exp (-c)) ∧
  (∀ (L : IntermediateField k Ω) (h : Ω) (c : EReal), c ≤ breadth L h ↔ ∀ c' < c, ∃ a ∈ L, c' < addVal (h - a)) ∧
  (∀ (L : IntermediateField k Ω) (θ : L → Ω) (c : EReal),
    c ≤ derivationOrderOn L θ ↔ ∀ h : L, h ≠ 0 → c + addVal (h : Ω) ≤ addVal (θ h))

end

def PerronPositiveBasisExists : Prop :=
  ∀ (r : ℕ) (g : Fin r → ℝ), LinearIndependent ℤ g → ∀ P : Finset ℝ,
    (∀ p ∈ P, p ∈ AddSubgroup.closure (Set.range g) ∧ 0 < p) →
    ∃ b : Fin r → ℝ, LinearIndependent ℤ b ∧
      AddSubgroup.closure (Set.range b) = AddSubgroup.closure (Set.range g) ∧ (∀ i, 0 < b i) ∧
      ∀ p ∈ P, ∃ n : Fin r → ℕ, p = ∑ i, (n i : ℝ) * b i

end Foliation.Curves.Local.Derivations
