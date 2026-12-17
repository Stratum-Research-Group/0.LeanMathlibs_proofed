import Foliation.AllRanks.Local.GradedData.GradedSetting
import Foliation.Statement.CodimOneInputsLocalToGlobal

universe u

namespace Foliation.AllRanks.Local.RuleLists

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase GradedData Foliation.Statement

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

noncomputable section

def MemRingOutsidePrime (S : StrictHenselianSetting k Ω E) (s : E) : Prop := ∃ a : S.affineRing, (a : E) = s ∧ a ∉ S.centrePrime

def realValuation (S : StrictHenselianSetting k Ω E) (h : E) : ℝ := addValReal (S.residueEval h)

def IsChartExponent (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (N : ℝ) : Prop := N ∈ c.lattice ∧ S.frame.valuePow N ∈ c.stageRing 0

def frameSelfFactor (S : StrictHenselianSetting k Ω E) (p : S.CoordIndex) : Ω := if p.isLeft then S.residueCoord p else 1

def rhoNegPart (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) : ℝ := max 0 (⨆ q : S.extendedTower.Index, -(c.radius q))

def sumCentreBoundsAddRhoNegPart (S : StrictHenselianSetting k Ω E) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) : ℝ :=
  (∑ q : S.extendedTower.Index, Cq (c.center q)) + rhoNegPart S c

def IsSupportedAtLevelZero {T : BlockTower Ω} (Q : RequirementRules T) : Prop :=
  ∀ j, 0 < j → ∀ d, Q.required j d = ∅ ∧ Q.latticeExponents j d = ∅ ∧ Q.maxIdealExponents j d = ∅ ∧ Q.residueConstants j d = ∅

structure TowerChartList (S : StrictHenselianSetting k Ω E) where
  monomials : Finset E
  positiveValues : Finset ℝ
  divisors : Finset E
  affineGenerators : Finset E
  coordNumDen : Finset E
  paramIntegralityFactor : Fin S.dim → E
  positiveMonomial : E
  divisorCofactors : E → Fin S.dim → E
  scaledList : Finset E
  scaleConstant : ℝ
  minScale : ℝ
  requiredConstants : Finset Ω
  towerDenominator : S.extendedTower.Index → Ω → Ω
  monomialValuationBound : ℕ

namespace TowerChartList

variable {S : StrictHenselianSetting k Ω E} (L : TowerChartList S)

def monomialsPlus : Set E := (L.monomials : Set E) ∪ (L.coordNumDen : Set E) ∪ Set.range L.paramIntegralityFactor

def unscaledList : Set E := (L.affineGenerators : Set E) ∪ (fun s => s / S.residueEvalInv (S.residueEval s)) '' L.monomialsPlus

def requiredList : Set E := L.unscaledList ∪ (fun h => S.liftedMonomial L.scaleConstant * h) '' (L.scaledList : Set E)

structure IsValid : Prop where
  monomials_mem : ∀ s ∈ L.monomials, MemRingOutsidePrime S s
  positiveValues_spec : ∀ γ ∈ L.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ
  divisors_mem : ∀ dd ∈ L.divisors, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime
  affineGenerators_spec : (L.affineGenerators : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (L.affineGenerators : Set E) = S.affineRing
  coordNumDen_spec : (∀ s ∈ L.coordNumDen, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ L.coordNumDen, ∃ b ∈ L.coordNumDen, S.residueCoordLift p = a / b
  paramIntegralityFactor_spec : ∀ i, MemRingOutsidePrime S (L.paramIntegralityFactor i) ∧ IsIntegral S.affineRing (L.paramIntegralityFactor i * S.regularParams i)
  positiveMonomial_spec : L.positiveMonomial ∈ L.monomials ∧ MemRingOutsidePrime S L.positiveMonomial ∧ 0 < realValuation S L.positiveMonomial ∧ realValuation S L.positiveMonomial ∈ L.positiveValues
  divisorCofactors_spec : ∀ dd ∈ L.divisors, dd = ∑ i, S.regularParams i * L.divisorCofactors dd i ∧ ∀ i, L.divisorCofactors dd i ∈ S.kummerNormalization ∧ L.divisorCofactors dd i ∈ L.scaledList
  scaleConstant_spec : L.scaleConstant ∈ divisibleValueGroup S.residueField ∧ 0 ≤ L.scaleConstant ∧ ∀ h ∈ L.scaledList, h ∈ S.strictHenselization ∧ 0 ≤ S.residueValuation (S.liftedMonomial L.scaleConstant * h)
  minScale_spec : L.minScale ∈ divisibleValueGroup S.residueField ∧ 0 ≤ L.minScale ∧ ∀ h ∈ L.requiredList, ∀ M : Fin S.dim → ℝ,
    (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ M i) → h ∈ S.valuationRingScaledHenselization M
  requiredConstants_spec : (L.requiredConstants : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ ∀ h ∈ L.requiredList, ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq →
    (L.requiredConstants : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent L.minScale)
  towerDenominator_spec : ∀ (p : S.extendedTower.Index) (a : Ω),
                       L.towerDenominator p a ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩
                         (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ∧
                       L.towerDenominator p a ≠ 0 ∧ (IsAlgebraic (S.lowerTowerField p.1.val) a →
                         IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
                           {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) (L.towerDenominator p a * a))
  monomialValuationBound_spec : 0 < L.monomialValuationBound ∧ ∀ γ ∈ L.positiveValues, ∑ j, |addValReal (S.frame.valueCoord j)| < (L.monomialValuationBound : ℝ) * γ

end TowerChartList

def MeetsTowerChartRules (S : StrictHenselianSetting k Ω E) (L : TowerChartList S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Prop :=
  c.IsTowerChart ∧

  (L.requiredConstants : Set Ω) ⊆ c.stageRing S.extendedTower.numBlocks ∧
  (∀ s ∈ L.monomialsPlus, c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (S.residueEval s)) (S.residueEval s)) ∧

  S.ChartMeetsDynamicRequirements Cq c ∧

  (∀ p : S.extendedTower.Index, c.IsMonomialTimesUnit p.1.val (addValReal (L.towerDenominator p (c.center p))) (L.towerDenominator p (c.center p)) ∧
    ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ∈ c.ringLocalizedMonomial p.1.val) ∧

  (∀ p : S.extendedTower.Index, ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p),
    ∀ a'' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ≠ a'' →
      c.IsMonomialTimesUnit p.1.val (addValReal (a' - a'')) (a' - a'') ∧ IsChartExponent S c |addValReal (a' - a'') - c.radius p|) ∧

  0 ≤ L.minScale ∧ (∀ i, L.minScale ≤ M i ∧ IsChartExponent S c (M i) ∧ IsChartExponent S c (M i - L.minScale)) ∧

  (∀ j, IsChartExponent S c (|addValReal (S.frame.valueCoord j)| / L.monomialValuationBound)) ∧
  (∀ γ ∈ L.positiveValues, IsChartExponent S c (γ - ∑ j, |addValReal (S.frame.valueCoord j)| / L.monomialValuationBound)) ∧

  (IsChartExponent S c L.scaleConstant ∧ IsChartExponent S c (S.centreBound Cq c.dataPairs) ∧ IsChartExponent S c (rhoNegPart S c) ∧ IsChartExponent S c (sumCentreBoundsAddRhoNegPart S Cq c) ∧
    ∀ q : S.extendedTower.Index, IsChartExponent S c (Cq (c.center q)) ∧ IsChartExponent S c (S.centreBound Cq c.dataPairs - c.radius q - Cq (c.center q)) ∧
      IsChartExponent S c (rhoNegPart S c + c.radius q)) ∧

  ∀ i, L.scaleConstant + realValuation S L.positiveMonomial ≤ M i ∧ IsChartExponent S c (M i - L.scaleConstant - realValuation S L.positiveMonomial)

def TowerChartListChoicesExist : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S →
    ∀ (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E) (genA nd : Finset E) (sI : Fin S.dim → E) (g1 : E)
      (dco : E → Fin S.dim → E) (scaled : Finset E),
      (∀ s ∈ Mon, MemRingOutsidePrime S s) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) →
      (∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) →
      ((genA : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (genA : Set E) = S.affineRing) →
      ((∀ s ∈ nd, MemRingOutsidePrime S s) ∧ ∀ p : S.CoordIndex, ∃ a ∈ nd, ∃ b ∈ nd, S.residueCoordLift p = a / b) →
      (∀ i, MemRingOutsidePrime S (sI i) ∧ IsIntegral S.affineRing (sI i * S.regularParams i)) →
      (g1 ∈ Mon ∧ MemRingOutsidePrime S g1 ∧ 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) →
      (∀ dd ∈ Div, dd = ∑ i, S.regularParams i * dco dd i ∧ ∀ i, dco dd i ∈ S.kummerNormalization ∧ dco dd i ∈ scaled) →
      (∀ h ∈ scaled, h ∈ S.strictHenselization) →
      ∃ (C M0 : ℝ) (S0 : Finset Ω) (Dn : S.extendedTower.Index → Ω → Ω) (Mx : ℕ),
        (⟨Mon, Pos, Div, genA, nd, sI, g1, dco, scaled, C, M0, S0, Dn, Mx⟩ : TowerChartList S).IsValid

def TowerChartRulesExist : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∃ Qup : RequirementRules S.extendedTower, Qup.IsAdmissible S.frame ∧
    ∀ Mf : (S.extendedTower.Index → Ω × ℝ) → Fin S.dim → ℝ,
      (∀ d i, Mf d i ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ Mf d i ∧ L.scaleConstant + realValuation S L.positiveMonomial ≤ Mf d i) →
    ∃ Q0 : RequirementRules S.extendedTower, Q0.IsAdmissible S.frame ∧ IsSupportedAtLevelZero Q0 ∧
    ∀ c : TowerChart S.frame S.extendedTower, c.IsTowerChart → Qup.Meets c → Q0.Meets c → MeetsTowerChartRules S L Cq c (Mf c.dataPairs)

def TowerChartRingProperties : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (L : TowerChartList S), L.IsValid → ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    ∀ (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S.residueField) → MeetsTowerChartRules S L Cq c M →
      L.requiredList ⊆ S.chartScaledHenselization c M ∧ (∀ i, S.regularParams i ∈ S.chartScaledHenselization c M) ∧
      (∀ γ ∈ L.positiveValues, ∃ b : Fin S.frame.valueRank → ℤ, (∀ i, 1 ≤ b i) ∧ γ = ∑ i, (b i : ℝ) * c.exponent i) ∧
      (∀ s ∈ L.monomials, ∃ v ∈ S.chartScaledHenselization c M, v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c M ∧
        ∃ b : Fin S.frame.valueRank → ℕ, s = v * ∏ i, S.chartMonomialCoord c i ^ b i) ∧
      (∀ dd ∈ L.divisors, ∃ g ∈ S.chartScaledHenselization c M, dd = (∏ i, S.chartMonomialCoord c i) * g) ∧
      (∀ x : S.chartScaledHenselization c M, S.residueEval (x : E) = 0 ↔ x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M) ∧
      ∃ h : S.kummerNormalization ≤ localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel,
        @Algebra.LocalIndEtale S.kummerNormalization (localizationAt (S.chartScaledHenselization c M) S.residueEvalKernel) _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def frameVector (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : S.CoordIndex ⊕ Fin S.dim → Ω
  | .inl p => S.residueEval (Statement.derivCoordCoeff S X p)
  | .inr l => if (l : ℕ) < S.numRoots then Statement.derivParamLogResidue S X l else Statement.derivParamResidue S X l

def boundedFrameVectors (S : StrictHenselianSetting k Ω E) : Set (S.CoordIndex ⊕ Fin S.dim → Ω) :=
  {v | (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → v (.inr l) = 0) ∧
    ∃ θ ∈ Curves.Local.Derivations.boundedDerivations k Ω, ∀ q, θ (S.residueCoord q) = v (.inl q) * frameSelfFactor S q}

def IsTangentDerivation (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : Prop :=
  ∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0

def FrameVectorStructure : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S →

    (∀ X, IsLogDerivation S X → (IsTangentDerivation S X ↔ ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0)) ∧

    (∀ v : S.CoordIndex → Ω, (∀ q, v q ∈ S.residueField) → ∃ X, IsLogDerivation S X ∧ IsHomogeneousDerivation S 0 X ∧ IsTangentDerivation S X ∧
      ∀ q, frameVector S X (.inl q) = v q) ∧
    (∀ X, IsLogDerivation S X → IsTangentDerivation S X → ∀ h ∈ S.kummerNormalization, S.residueEval (X h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h)) ∧

    (∃ W : Submodule Ω (S.CoordIndex ⊕ Fin S.dim → Ω), (W : Set _) = boundedFrameVectors S ∧
      Module.finrank Ω W + (S.denseBlockLength + (S.dim - S.numRoots)) = Fintype.card (S.CoordIndex ⊕ Fin S.dim) ∧
      ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Pi.single (.inr i) 1 ∈ W) ∧

    (∀ X, IsLogDerivation S X → IsTangentDerivation S X →
      (frameVector S X ∈ boundedFrameVectors S ↔ ∃ θ ∈ Curves.Local.Derivations.boundedDerivations k Ω, ∀ h ∈ S.kummerNormalization, θ (S.residueEval h) = S.residueEval (X h))) ∧

    ∀ v : S.CoordIndex ⊕ Fin S.dim → Ω, ∃! w : (S.CoordIndex ⊕ Fin S.dim → Ω) × (S.CoordIndex ⊕ Fin S.dim → Ω),
      w.1 ∈ boundedFrameVectors S ∧ v = w.1 + w.2 ∧
      ∀ j, w.2 j ≠ 0 → (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ j = .inr l) ∨
        (∃ p : S.extendedTower.Index, (p.1 : ℕ) = S.thickTower.numBlocks ∧ 0 < S.denseBlockLength ∧ j = .inl (.inr (.inr p)))

def remainderExponents (S : StrictHenselianSetting k Ω E) (C CT : ℝ) (Mv : Fin S.dim → ℝ) : Set ℝ :=
  {N | ∃ j, N = Mv j - C - CT} ∪ {N | ∃ j, N = Mv j - C} ∪
  {N | ∃ i l : Fin S.dim, (i : ℕ) < S.numRoots ∧ S.numRoots ≤ (l : ℕ) ∧ N = Mv i - Mv l - C} ∪
  {N | ∃ l l' l'' : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) ∧ N = Mv l' + Mv l'' - Mv l - C}

def ChartAdaptedToDerivation (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E) (C M0 : ℝ) (Cq : Ω → ℝ)
    (c : TowerChart S.frame S.extendedTower) (Mv : Fin S.dim → ℝ) : Prop :=
  c.IsTowerChart ∧ S.IsCentreBoundAdmissible Cq ∧ S.ChartMeetsDynamicRequirements Cq c ∧
  C ∈ divisibleValueGroup S.residueField ∧ 0 ≤ C ∧ M0 ∈ divisibleValueGroup S.residueField ∧ 0 ≤ M0 ∧
  C ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧
  S.frame.valuePow C ∈ c.stageRing 0 ∧ S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 ∧
  (∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0) ∧
  (∀ i, Mv i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ Mv i ∧ Mv i ∈ c.lattice ∧ S.frame.valuePow (Mv i) ∈ c.stageRing 0 ∧
    S.frame.valuePow (Mv i - M0) ∈ c.stageRing 0) ∧
  (∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, S.liftedMonomial C * h ∈ S.chartScaledHenselization c Mv)

def DerivationExpansionFormula : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ X : Derivation k E E, IsLogDerivation S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (Mv : Fin S.dim → ℝ) (N : ℝ),
      ChartAdaptedToDerivation S X fpc aij Bco eli elll C M0 Cq c Mv → N ∈ divisibleValueGroup S.residueField →
      (∀ Nr ∈ remainderExponents S C (S.centreBound Cq c.dataPairs) Mv, Nr - N ∈ c.lattice ∧ S.frame.valuePow (Nr - N) ∈ c.stageRing 0) →
      MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial N) (X - principalPart S X Bco Mv)

def SameBaseData (S S' : StrictHenselianSetting k Ω E) : Prop :=
  S'.residueField = S.residueField ∧ S'.functionField = S.functionField ∧ S'.affineRing = S.affineRing ∧
  ((↑) '' (S'.centrePrime : Set S'.affineRing) : Set E) = (↑) '' (S.centrePrime : Set S.affineRing) ∧
  S'.localRing = S.localRing ∧ S'.kummerNormalization = S.kummerNormalization ∧ (∀ h ∈ S.localRing, S'.residueMap h = S.residueMap h) ∧
  (∀ h ∈ S.kummerNormalization, S'.residueEval h = S.residueEval h) ∧
  S'.dim = S.dim ∧ S'.numRoots = S.numRoots ∧ S'.rootDegree = S.rootDegree ∧
  ∀ (i : Fin S.dim) (i' : Fin S'.dim), (i : ℕ) = i' → (i : ℕ) < S.numRoots → S'.regularParams i' = S.regularParams i

def IsSliceCoordinate (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (u : E) : Prop :=
  (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ u = S.scaledParam M l) ∨
  ∃ p : S.extendedTower.Index, u = S.residueEvalInv (c.normalizedCoord p) ∧
    (c.center p ≠ 0 → ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ≠ c.center p → addValReal (c.center p - a') ≤ c.radius p)

def IsUnitInSubalgebra (R : Subalgebra k E) (v : E) : Prop := v ∈ R ∧ v ≠ 0 ∧ v⁻¹ ∈ R

def UnboundedDerivationHasUnitCoordinate : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E), IsGradedStandard S → ∀ (a : Fin S.dim → ℤ) (X : Derivation k E E), IsLogDerivation S X → IsHomogeneousDerivation S a X →
    frameVector S X ∉ boundedFrameVectors S →
    ∀ (Mon : Finset E) (Pos : Finset ℝ) (Div : Finset E),
      (∀ s ∈ Mon, MemRingOutsidePrime S s) → (∀ γ ∈ Pos, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) →
      (∀ dd ∈ Div, ∃ a : S.affineRing, (a : E) = dd ∧ a ∈ S.centrePrime) →
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ s ∈ Mon, IsIntegral S.affineRing (s * S.regularParams i)) →
      (∃ g1 ∈ Mon, 0 < realValuation S g1 ∧ realValuation S g1 ∈ Pos) →
      ∃ S' : StrictHenselianSetting k Ω E, IsGradedStandard S' ∧ SameBaseData S S' ∧
      ∃ L : TowerChartList S', L.IsValid ∧ L.monomials = Mon ∧ L.positiveValues = Pos ∧ L.divisors = Div ∧
      ∃ Cq : Ω → ℝ, S'.IsCentreBoundAdmissible Cq ∧
      ∃ (c : TowerChart S'.frame S'.extendedTower) (M : Fin S'.dim → ℝ), (∀ i, M i ∈ divisibleValueGroup S'.residueField) ∧ MeetsTowerChartRules S' L Cq c M ∧
      ∃ γ : ℝ, γ ∈ c.lattice ∧ MemMonomialMulLogDerivations (S'.chartScaledHenselization c M) (S'.chartBoundary c M) (S'.liftedMonomial γ) X ∧
      ∃ u1 : E, IsSliceCoordinate S' c M u1 ∧ IsUnitInSubalgebra (S'.chartScaledHenselization c M) (S'.liftedMonomial (-γ) * X u1)

end

end Foliation.AllRanks.Local.RuleLists
