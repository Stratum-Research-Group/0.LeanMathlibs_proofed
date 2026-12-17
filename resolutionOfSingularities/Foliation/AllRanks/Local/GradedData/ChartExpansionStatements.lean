import Foliation.AllRanks.Local.GradedData.GradedSetting

universe u

namespace Foliation.AllRanks.Local.GradedData

open Curves.LocalToGlobal StrictHenselianSetting Foliation.Statement Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

def FrameExpansionsOverGradedRing : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S →
    DualDerivationsExist S ∧
    (∀ h ∈ S.strictHenselization, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i) ∧
    (∀ X : Derivation k E E, InHenselLogDerivations S X →
      ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
        (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll) ∧
    ∀ X : Derivation k E E, IsLogDerivation S X → (∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) →
      ∀ h ∈ S.kummerNormalization, S.residueEval (X h) = derivationToFun (Statement.residueDerivation S X) (S.residueEval h)

def ChartExpansionGeneralExponents : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ X : Derivation k E E, InHenselLogDerivations S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M : ℝ) (Mv : Fin S.dim → ℝ),
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Mv i = 2 * M) →
      TowerChartHypotheses S X fpc aij Bco eli elll C M0 Cq c M Mv →
      (∀ i, S.frame.valuePow (Mv i - M / 2) ∈ c.stageRing 0) →
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.frame.valuePow (3 * M / 2 - Mv l + S.centreBound Cq c.dataPairs) ∈ c.stageRing 0) →
      (∀ l l' l'' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) → S.numRoots ≤ (l'' : ℕ) →
        S.frame.valuePow (Mv l' + Mv l'' - Mv l - M / 2 + S.centreBound Cq c.dataPairs) ∈ c.stageRing 0) →
      MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial (M / 2 - C - S.centreBound Cq c.dataPairs)) (X - principalPart S X Bco Mv)

def ChartExpansionHalfExponents : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ X : Derivation k E E, InHenselLogDerivations S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M' : ℝ) (lam' : Fin S.dim → ℝ),
      TowerChartHypotheses S X fpc aij Bco eli elll C M0 Cq c M' (fun i => if (i : ℕ) < S.numRoots then 2 * M' else M' - lam' i) →
      (∀ i : Fin S.dim, S.frame.valuePow ((if (i : ℕ) < S.numRoots then 2 * M' else M' - lam' i) - M' / 2) ∈ c.stageRing 0) →
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.frame.valuePow (M' / 2 + lam' l + S.centreBound Cq c.dataPairs) ∈ c.stageRing 0) →
      (∀ l l' l'' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) → S.numRoots ≤ (l'' : ℕ) →
        S.frame.valuePow (M' / 2 - lam' l' - lam' l'' + lam' l + S.centreBound Cq c.dataPairs) ∈ c.stageRing 0) →
      MemMonomialMulLogDerivations (S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M' else M' - lam' i))
        (S.chartBoundary c (fun i => if (i : ℕ) < S.numRoots then 2 * M' else M' - lam' i))
        (S.liftedMonomial (M' / 2 - C - S.centreBound Cq c.dataPairs))
        (X - principalPart S X Bco (fun i => if (i : ℕ) < S.numRoots then 2 * M' else M' - lam' i))

noncomputable def linearPatternExponentSet (S : StrictHenselianSetting k Ω E) (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (pos : Fin S.dim → ℕ)
    (s0 M : ℝ) : Set ℝ :=
  {C, S.centreBound Cq c.dataPairs, |s0|, M} ∪
    {N | ∃ p : S.extendedTower.Index, N = Cq (c.center p) ∨ N = S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)} ∪
    {N | ∃ i : Fin S.dim, N = blockExponents S pos s0 M i - M0}

def ChartHypothesesLinearPattern (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E) (C M0 : ℝ) (Cq : Ω → ℝ)
    (c : TowerChart S.frame S.extendedTower) (pos : Fin S.dim → ℕ) (s0 M : ℝ) : Prop :=
  c.IsTowerChart ∧ S.IsCentreBoundAdmissible Cq ∧ S.ChartMeetsDynamicRequirements Cq c ∧
  C ∈ divisibleValueGroup S.residueField ∧ 0 ≤ C ∧ M0 ∈ divisibleValueGroup S.residueField ∧ 0 ≤ M0 ∧ s0 ∈ divisibleValueGroup S.residueField ∧ M ∈ divisibleValueGroup S.residueField ∧
  M0 ≤ M - S.dim * |s0| ∧
  C ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧ M0 ∈ c.lattice ∧ M ∈ c.lattice ∧ s0 ∈ c.lattice ∧
  (∀ N ∈ linearPatternExponentSet S C M0 Cq c pos s0 M, S.frame.valuePow N ∈ c.stageRing 0) ∧
  (∀ l, pos l < S.dim) ∧
  (∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, S.liftedMonomial C * h ∈ S.chartScaledHenselization c (blockExponents S pos s0 M))

def ChartExpansionLinearExponents : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ X : Derivation k E E, InHenselLogDerivations S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (pos : Fin S.dim → ℕ) (s0 M : ℝ),
      ChartHypothesesLinearPattern S X fpc aij Bco eli elll C M0 Cq c pos s0 M →
      MemMonomialMulLogDerivations (S.chartScaledHenselization c (blockExponents S pos s0 M)) (S.chartBoundary c (blockExponents S pos s0 M))
        (S.liftedMonomial (M - S.errorExponent C (S.centreBound Cq c.dataPairs) s0)) (X - principalPart S X Bco (blockExponents S pos s0 M))

def GoodScalingNonzeroConstantTerm : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ X : Derivation k E E, IsLogDerivation S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M : ℝ),
      (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ Statement.derivParamResidue S X l ≠ 0) →
      TowerChartHypotheses S X fpc aij Bco eli elll C M0 Cq c M (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) →
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l ≠ 0 →
        c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Statement.derivParamResidue S X l)) (Statement.derivParamResidue S X l) ∧
        S.frame.valuePow (addValReal (Statement.derivParamResidue S X l) - (Statement.minParamResidueValuation S X).toReal) ∈ c.stageRing 0) →
      0 < M → (Statement.minParamResidueValuation S X).toReal + C + S.centreBound Cq c.dataPairs < M →
      S.frame.valuePow (M - (Statement.minParamResidueValuation S X).toReal - C - S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 →
      (Statement.minParamResidueValuation S X).toReal - M ∈ c.lattice ∧
      MemMonomialMulLogDerivations (S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M))
        (S.chartBoundary c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M)) (S.liftedMonomial ((Statement.minParamResidueValuation S X).toReal - M)) X ∧
      ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l ≠ 0 → addValReal (Statement.derivParamResidue S X l) = (Statement.minParamResidueValuation S X).toReal →
        S.liftedMonomial (M - (Statement.minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l) ∈
                         S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) ∧
        S.liftedMonomial (M - (Statement.minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l) ≠ 0 ∧
        (S.liftedMonomial (M - (Statement.minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l))⁻¹ ∈
                         S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M)

def NormalSpaceConnectionBlockBasis : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ (X : Derivation k E E) (a : Fin S.dim → ℤ), IsLogDerivation S X → IsHomogeneousDerivation S a X →
    (∀ h ∈ S.kummerNormalization, S.residueEval h = 0 → S.residueEval (X h) = 0) → (∃ h ∈ S.kummerNormalization, S.residueEval (X h) ≠ 0) →
    boundaryMonomial S a ∈ S.functionField ∧
    ∃ (N : Fin S.dim → E) (dg : Fin S.dim → Fin S.dim → ℤ) (pos blk : Fin S.dim → ℕ) (qlen : ℕ → ℕ)
      (β : Fin S.dim → Fin S.dim → E),
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → N i = S.regularParams i) ∧
      (∀ l, N l ∈ S.kummerNormalization ∧ IsHomogeneousOfDegree S (dg l) (N l)) ∧
      (∀ x : S.kummerNormalization, x ∈ Ideal.span {z : S.kummerNormalization | ∃ l, (z : E) = N l} ↔
        CompleteModels.IsNonunitIn (S.kummerNormalization : Set E) (x : E)) ∧
      IsBlockIndexing S pos blk qlen ∧
      (∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) → blk l = blk l' → boundaryMonomial S (dg l - dg l') ∈ S.functionField) ∧
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → pos l + 1 < qlen (blk l) →
        ∃ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) ∧ blk l' = blk l ∧ pos l' = pos l + 1 ∧ InSqAddBoundaryIdeal S N (X (N l) - N l')) ∧
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → pos l + 1 = qlen (blk l) →
        (∀ l', β l l' ∈ S.kummerNormalization) ∧ (∀ l', β l l' ≠ 0 → S.numRoots ≤ (l' : ℕ) ∧ blk l' = blk l) ∧
        InSqAddBoundaryIdeal S N (X (N l) + ∑ l', β l l' * N l'))

def IsCompanionForm (S : StrictHenselianSetting k Ω E) (Bco : Fin S.dim → Fin S.dim → E) (pos blk : Fin S.dim → ℕ) (qlen : ℕ → ℕ)
    (α : ℕ → ℕ → Ω) : Prop :=
  IsBlockIndexing S pos blk qlen ∧
  ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) →
    Bco l l' = if pos l + 1 < qlen (blk l) then (if blk l' = blk l ∧ pos l' = pos l + 1 then 1 else 0)
      else (if blk l' = blk l then -S.residueEvalInv (α (blk l) (pos l')) else 0)

noncomputable def minimalSlope (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (blk : Fin S.dim → ℕ) (qlen : ℕ → ℕ)
    (α : ℕ → ℕ → Ω) : EReal := by
  classical
  exact min (⨅ (l : Fin S.dim) (j : Fin S.dim), if S.numRoots ≤ (l : ℕ) ∧ (j : ℕ) < qlen (blk l) ∧ α (blk l) j ≠ 0 then
      ((addValReal (α (blk l) j) / ((qlen (blk l) : ℝ) - j) : ℝ) : EReal) else ⊤)
      (⨅ i : Fin S.dim, if (i : ℕ) < S.numRoots ∧ Statement.derivParamLogResidue S X i ≠ 0 then ((addValReal (Statement.derivParamLogResidue S X i) : ℝ) : EReal) else ⊤)

def ResidueDerivationGoodScaling (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (c : TowerChart S.frame S.extendedTower) (γT : ℝ) : Prop :=
  γT ∈ divisibleValueGroup S.residueField ∧ γT ∈ c.lattice ∧
    ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
      (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow (-γT) * derivationToFun (Statement.residueDerivation S X) (h : Ω)) ∧
      IsGoodLogDerivation c θ

def GoodScalingResidueDerivationNonzero : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsGradedStandard S → ∀ X : Derivation k E E, IsLogDerivation S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S X l = 0) → Statement.residueDerivation S X ≠ 0 →
    ∀ (pos blk : Fin S.dim → ℕ) (qlen : ℕ → ℕ) (α : ℕ → ℕ → Ω), IsCompanionForm S Bco pos blk qlen α →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
      (s0 : EReal) = min (γT : EReal) (minimalSlope S X blk qlen α) →
      ChartHypothesesLinearPattern S X fpc aij Bco eli elll C M0 Cq c pos s0 M →
      ResidueDerivationGoodScaling S X c γT →
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Statement.derivParamLogResidue S X i ≠ 0 →
        c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (Statement.derivParamLogResidue S X i)) (Statement.derivParamLogResidue S X i) ∧ S.frame.valuePow (addValReal (Statement.derivParamLogResidue S X i) - s0) ∈ c.stageRing 0) →
      (∀ l : Fin S.dim, ∀ j : ℕ, S.numRoots ≤ (l : ℕ) → j < qlen (blk l) → α (blk l) j ≠ 0 →
        c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (α (blk l) j)) (α (blk l) j) ∧
        S.frame.valuePow (addValReal (α (blk l) j) - ((qlen (blk l) : ℝ) - j) * s0) ∈ c.stageRing 0) →
      S.frame.valuePow (γT - s0) ∈ c.stageRing 0 →
      0 < M - S.errorExponent C (S.centreBound Cq c.dataPairs) s0 - s0 → S.frame.valuePow (M - S.errorExponent C (S.centreBound Cq c.dataPairs) s0 - s0) ∈ c.stageRing 0 →
      s0 ∈ divisibleValueGroup S.residueField ∧ s0 ∈ c.lattice ∧ S.IsGoodChartLogDerivation c (blockExponents S pos s0 M) (S.liftedMonomial (-s0) • X) ∧
      (s0 = γT → ∀ p : S.extendedTower.Index,
        S.liftedMonomial (-γT) * X (S.residueEvalInv (c.normalizedCoord p)) - S.residueEvalInv (S.frame.valuePow (-γT) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)) ∈ S.chartScaledHenselization c (blockExponents S pos s0 M) ∧
        ‖S.residueEval (S.liftedMonomial (-γT) * X (S.residueEvalInv (c.normalizedCoord p)) - S.residueEvalInv (S.frame.valuePow (-γT) * derivationToFun (Statement.residueDerivation S X) (c.normalizedCoord p)))‖ < 1)

end Foliation.AllRanks.Local.GradedData
