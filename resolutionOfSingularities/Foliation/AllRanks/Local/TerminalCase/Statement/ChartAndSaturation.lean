import Foliation.AllRanks.Local.TerminalCase.Statement.ChartData
import Foliation.AllRanks.Local.TerminalCase.Statement.FrameAndLattices
import Foliation.AllRanks.Local.TerminalCase.Statement.FromBridge
import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u

namespace Foliation.AllRanks.Local.TerminalCase.Statement

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

namespace TerminalChartData

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (CS : TerminalChartData TS)

noncomputable def frameSpan : Submodule CS.finalChart (Derivation k CS.finalChart CS.finalChart) :=
  Submodule.span CS.finalChart {V | ∃ j, ∀ s : CS.finalChart, ((V s : CS.finalChart) : E) = TS.frameDeriv j s}

end TerminalChartData

def FrameDerivPreservesResidueField : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ j, (∀ a : algClosureInCompletion S.residueField, ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) ∧
      ⊥ < derivationOrderOn (algClosureInCompletion S.residueField) (fun a => ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω))

def FrameBracketIntegral : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∃ c : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → E, ∀ i j,
      ⁅TS.frameDeriv i, TS.frameDeriv j⁆ = ∑ l, c i j l • TS.frameDeriv l ∧
      (∀ l, S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * c i j l ∈ S.kummerNormalization ∧
        (∃ a, IsHomogeneousOfDegree S a (S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * c i j l)) ∧ 0 ≤ S.residueValuation (c i j l)) ∧
      TS.toCoordData.algebroid.bracket (TS.frame.scaledFrameMatrix S.frame i) (TS.frame.scaledFrameMatrix S.frame j) = ∑ l, S.residueEval (c i j l) • TS.frame.scaledFrameMatrix S.frame l

def SaturatingElementExists : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∃ g : E, IsSaturatingElement TS g

def FrameDerivExpansion : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ j, ∃ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S (TS.frameDeriv j) fpc aij Bco eli elll ∧
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S (TS.frameDeriv j) l = 0) ∧
      (∀ (l l' : Fin (S.dim - S.numRoots)) (a b : Fin S.dim), (a : ℕ) = S.numRoots + l → (b : ℕ) = S.numRoots + l' →
        S.residueEval (Bco a b) = TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j) l l') ∧
      (∀ (i : Fin S.numRoots) (a : Fin S.dim), (a : ℕ) = i → Statement.derivParamLogResidue S (TS.frameDeriv j) a = TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i) ∧
      ∀ p : S.CoordIndex, S.residueEval (Statement.derivCoordCoeff S (TS.frameDeriv j) p) = TS.frame.scaledFrameAnchor S.frame j (S.residueCoord p) / frameSelfFactor S p

def TerminalChartExists : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ (D : RationalCharts.UniformizationData k Ω E), SameTowerData S D → D.StandingConventions →
      (∀ a ∈ D.monomials, a ∉ D.supportPrime) → (∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) → (∀ a ∈ D.divisorEquations, a ∈ D.supportPrime) →
    ∃ CS : TerminalChartData TS, CS.IsTerminalChart ∧ ListsMatch S D CS.ruleList

def DenseBlockIntegral : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ (M C : ℝ) (zd : BlockData Ω S.denseBlockLength), M ∈ divisibleValueGroup S.residueField → (∀ j, (TS.denseBlockData j).IsCoeffBound C) →
      (∀ i, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock i)) →
      (∀ i, zd.radius i = M - TS.adaptedExponent₁ i) → TS.denseBlockDataNoDeriv.IsValidDenseData zd → (∀ i, zd.center i ∈ henselizationField S.residueField) →
      (∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow C * x ∈ (TS.denseBlockData j).denseHenselAlgebra zd) →
      TS.τ₀ + 1 ≤ M - exponentMax TS.adaptedExponent₁ - C - 1 → 0 < M - (exponentMax TS.adaptedExponent₁ + exponentSpread TS.adaptedExponent₁ + 2 * C + 1) →
    ∀ Cev : ℝ, Cev ∈ divisibleValueGroup S.residueField → 2 * C + 1 ≤ Cev →
      (∀ j i, S.frame.valuePow Cev * (TS.denseBlockData j).derivationOfDenseDifference zd i ∈ (TS.denseBlockData j).denseHenselAlgebra zd ∧
        ∀ q, S.frame.valuePow Cev * (TS.denseBlockData j).approxConnectionEntry zd i q ∈ (TS.denseBlockData j).denseHenselAlgebra zd) →
      ∀ (j : Fin TS.ρ) (i q : Fin S.denseBlockLength), ‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) zd Cev i q + (if i = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) else 0) - TS.adaptedConnMatrix₁ j i q‖ < 1 ∧
        (‖Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) zd Cev i q‖ ≤ 1) ∧
        ((TS.denseBlockData j).normalizedEvalDerivative zd Cev i = 0 ∨ ‖(TS.denseBlockData j).normalizedEvalDerivative zd Cev i‖ < 1)

def ResidueChartAdmissible : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart → ∀ hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock, ∀ j,
      (TS.denseBlockData j).IsAdmissibleChart CS.ruleList.scaleConstant CS.ruleList.scaleConstant CS.denseCentres (chartOfTowerSnoc hT CS.chart) ∧
      (∀ i : Fin S.denseBlockLength, (TS.denseBlockData j).InXPowMulChart (chartOfTowerSnoc hT CS.chart) (CS.thickErrorExponent (CS.thickShift hT j))
        ((TS.denseBlockData j).derivationFn ((TS.denseBlockData j).denseCoordinate CS.denseCentres i) -
          (CS.denseDrift j i + ∑ q : Fin S.denseBlockLength, (CS.denseConnMatrix j i q + (if i = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) else 0)) *
            (TS.denseBlockData j).denseCoordinate CS.denseCentres q - TS.frame.logDerivOfMonomial S.frame j CS.denseExponent * (TS.denseBlockData j).denseCoordinate CS.denseCentres i))) ∧
      (∀ i q : Fin S.denseBlockLength, ‖CS.denseConnMatrix j i q + (if i = q then TS.frame.logDerivOfMonomial S.frame j (TS.adaptedExponent₁ i) else 0) - TS.adaptedConnMatrix₁ j i q‖ < 1) ∧
      (∀ i q, CS.denseConnMatrix j i q ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks) ∧
      (∀ g ∈ CS.chart.lattice, TS.frame.logDerivOfMonomial S.frame j g ∈ (chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks) ∧
      ∀ i, CS.denseDrift j i = 0 ∨ ‖CS.denseDrift j i‖ < 1

def ResidueFrameDerivInLattice : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart → ∀ j,
      ((TS.τ₀ + 1 : ℝ) : EReal) ≤
        derivationOrderOn (TS.denseBlockData j).towerTopField (fun a => TS.frame.scaledFrameAnchor S.frame j a - (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant a) ∧

      (∀ hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock,
        ∃ V : Derivation k (TS.denseBlockData j).denseTopField (TS.denseBlockData j).denseTopField,
          (∀ a : (TS.denseBlockData j).denseTopField, ((V a : (TS.denseBlockData j).denseTopField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) ∧
          V ∈ (chartOfTowerSnoc hT CS.chart).logDerivations ∧
          (∀ (p : (TS.denseBlockData j).towerSnocDense.Index) (s : (TS.denseBlockData j).denseTopField), (s : Ω) = (chartOfTowerSnoc hT CS.chart).normalizedCoord p →
            ((V s : (TS.denseBlockData j).denseTopField) : Ω) ∈ normLtOneInSubalgebra ((chartOfTowerSnoc hT CS.chart).stageRing (TS.denseBlockData j).towerSnocDense.numBlocks)) ∧
          ∃ W ∈ (chartOfTowerSnoc hT CS.chart).logDerivations, ∀ a : (TS.denseBlockData j).denseTopField,
            ((V a : (TS.denseBlockData j).denseTopField) : Ω) - ((TS.denseBlockData j).sharpDerivationDenseFn CS.denseCentres CS.ruleList.scaleConstant a +
              ∑ i, TS.frame.scaledFrameAnchor S.frame j ((TS.denseBlockData j).denseCoordinate CS.denseCentres i) *
                (((TS.denseBlockData j).partialDenseCoordinate (chartOfTowerSnoc hT CS.chart) i a : (TS.denseBlockData j).denseTopField) : Ω)) =
            S.frame.valuePow ((TS.denseBlockData j).minDenseExponent CS.denseCentres - CS.ruleList.scaleConstant - CS.thickShift hT j) * ((W a : (TS.denseBlockData j).denseTopField) : Ω)) ∧

      (∀ hT : S.extendedTower = rescaledTower S.frame TS.tower TS.towerShift,
        ∃ V : Derivation k (TS.denseBlockData j).towerTopField (TS.denseBlockData j).towerTopField,
          (∀ a : (TS.denseBlockData j).towerTopField, ((V a : (TS.denseBlockData j).towerTopField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) ∧
          V ∈ (chartOfTowerEq hT CS.chart).logDerivations ∧
          ∀ (p : (rescaledTower S.frame TS.tower TS.towerShift).Index) (s : (TS.denseBlockData j).towerTopField), (s : Ω) = (chartOfTowerEq hT CS.chart).normalizedCoord p →
            ((V s : (TS.denseBlockData j).towerTopField) : Ω) ∈ normLtOneInSubalgebra ((chartOfTowerEq hT CS.chart).stageRing (rescaledTower S.frame TS.tower TS.towerShift).numBlocks))

def FrameDerivInChartLattice : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart → ∀ j,
      MemMonomialMulLogDerivations CS.finalChart (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent)) (S.liftedMonomial CS.errorExponent) (TS.frameDeriv j - principalPart S (TS.frameDeriv j) (CS.connCoeff j) (TS.chartExponents CS.completionExponent)) ∧
      TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent) ∧
      ∀ q : TowerCoordIdx S, TS.frameDeriv j (towerCoordU S CS.chart (TS.chartExponents CS.completionExponent) q) ∈ chartMaxIdeal CS.finalChart S

def FrameSpanFree : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
      LinearIndependent E TS.frameDeriv ∧ (∀ j, TS.frameDeriv j ∈ RationalCharts.extendedFoliation S.functionField TS.foliation ∧ TS.frameDeriv j ∈ S.chartLogDerivations CS.chart (TS.chartExponents CS.completionExponent)) ∧
      ∀ i j, ∃ c : Fin TS.ρ → E, (∀ l, c l ∈ CS.finalChart) ∧ ⁅TS.frameDeriv i, TS.frameDeriv j⁆ = ∑ l, c l • TS.frameDeriv l

def FrameSpanIsSG : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
      ∃ _ : IsLocalRing CS.finalChart, RationalCharts.IsStronglyGood CS.frameSpan

def NormalizationAwayEtale : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
      normalizationInParams S ≤ CS.finalChart ∧
      (∃ h : adjoinInverse (normalizationInParams S) CS.saturatingElement ≤ chartAwayFromBoundary S CS.chart (TS.chartExponents CS.completionExponent),
        @IndEtale.IsIndEtaleWide (adjoinInverse (normalizationInParams S) CS.saturatingElement) (chartAwayFromBoundary S CS.chart (TS.chartExponents CS.completionExponent)) _ _
          (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
      (∀ q, derivFrame S q ∈ logDerivations (chartAwayFromBoundary S CS.chart (TS.chartExponents CS.completionExponent)) (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent))) ∧
      ∀ V ∈ logDerivations (chartAwayFromBoundary S CS.chart (TS.chartExponents CS.completionExponent)) (S.chartBoundary CS.chart (TS.chartExponents CS.completionExponent)), ∃ cf : S.CoordIndex ⊕ Fin S.dim → E,
        (∀ q, cf q ∈ chartAwayFromBoundary S CS.chart (TS.chartExponents CS.completionExponent)) ∧ V = ∑ q, cf q • derivFrame S q

def FoliationSaturatedAtChart : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
      RationalCharts.logFoliationOn S.functionField TS.foliation CS.finalChart (chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)) = CS.frameSpan ∧
      RationalCharts.IsFreeStronglyGoodAt S.functionField TS.foliation CS.finalChart (chartBoundary S CS.chart (TS.chartExponents CS.completionExponent))

def SaturationAlongBoundary : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ CS : TerminalChartData TS, CS.IsTerminalChart →
    ∀ (i : Fin S.frame.valueRank), ∀ θ ∈ RationalCharts.logFoliationOn S.functionField TS.foliation CS.finalChart (chartBoundary S CS.chart (TS.chartExponents CS.completionExponent)),
      ∃ s : CS.finalChart, s ∉ Ideal.span {toSubalgebraOrZero CS.finalChart (S.chartMonomialCoord CS.chart i)} ∧ s • θ ∈ CS.frameSpan

def TerminalSettingDataExists : Prop :=
  ∀ (n ρ : ℕ) (D : RationalCharts.UniformizationData k Ω E) (ch : LieAlgebroid.FrameAndBasisChoice D ρ), CharZero k → ch.IsAdmissible n →
    LieAlgebroid.ImageLiesInContinuous D →
    ∀ bd : LieAlgebroid.ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    (∀ g : Fin ρ → Ω, g ≠ 0 → tauSeminorm ch.frameOfResidueField T₁ T₂ g ≤ bd.toAlgebroid.anchorOrder g) →
    ∃ (S : StrictHenselianSetting k Ω E) (TS : TerminalSettingData S (LieAlgebroid.KummerGradingGroup D)), SameTowerData S D ∧ TS.IsTerminalSettingData ∧
      RationalCharts.extendedFoliation S.functionField TS.foliation = RationalCharts.extendedFoliation D.K D.F ∧
      ∃ e : Fin TS.ρ ≃ Fin ρ, ∀ j, TS.derivBasis j = ch.basis (e j) ∧ TS.anchor j = bd.anchor (e j)

def TerminalCaseConclusion : Prop :=
  ∀ (n ρ : ℕ) (D : RationalCharts.UniformizationData k Ω E) (ch : LieAlgebroid.FrameAndBasisChoice D ρ), CharZero k → ch.IsAdmissible n →
    LieAlgebroid.ImageLiesInContinuous D →
    ∀ bd : LieAlgebroid.ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    ∀ (T₁ : TurrittinDecomp bd.firstNormalModule) (T₂ : TurrittinDecomp bd.secondNormalModule), T₁.IsTurrittin ch.frameOfResidueField → T₂.IsTurrittin ch.frameOfResidueField →
    (∀ g : Fin ρ → Ω, g ≠ 0 → tauSeminorm ch.frameOfResidueField T₁ T₂ g ≤ bd.toAlgebroid.anchorOrder g) →
    LieAlgebroid.HasRationalGoodChart D

end Foliation.AllRanks.Local.TerminalCase.Statement
