import Foliation.AllRanks.Local.TerminalCase.Statement.ChartAndSaturation
import Foliation.AllRanks.Local.RuleLists.ListLeadingCoefficient

universe u

namespace Foliation.AllRanks.Local.TerminalCase

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def ExistsScaledList : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : Statement.TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ (D : RationalCharts.UniformizationData k Ω E), SameTowerData S D → D.StandingConventions →
      (∀ a ∈ D.monomials, a ∉ D.supportPrime) → (∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup S.residueField ∧ 0 < γ) → (∀ a ∈ D.divisorEquations, a ∈ D.supportPrime) →
    ∀ g : E, Statement.IsSaturatingElement TS g →
    ∀ (fpc : Fin TS.ρ → S.CoordIndex → Fin S.dim → E) (aij : Fin TS.ρ → Fin S.dim → Fin S.dim → E)
      (Bco eli : Fin TS.ρ → Fin S.dim → Fin S.dim → E) (elll : Fin TS.ρ → Fin S.dim → Fin S.dim → Fin S.dim → E),
      (∀ j, HasCoefficientExpansions S (TS.frameDeriv j) (fpc j) (aij j) (Bco j) (eli j) (elll j)) →
    ∀ cst : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → E,
      (∀ i j, ⁅TS.frameDeriv i, TS.frameDeriv j⁆ = ∑ l, cst i j l • TS.frameDeriv l) →
      (∀ i j l, S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * cst i j l ∈ S.kummerNormalization ∧
        (∃ a, IsHomogeneousOfDegree S a (S.liftedMonomial (TS.frame.frameExponent l - TS.frame.frameExponent i - TS.frame.frameExponent j) * cst i j l)) ∧ 0 ≤ S.residueValuation (cst i j l)) →
    ∀ C0 : ℝ,
    ∃ L : TowerChartList S, L.IsValid ∧ IsLeadingCoeffOfIrreducible S L.towerDenominator ∧ ListsMatch S D L ∧ g ∈ L.monomialsPlus ∧ C0 ≤ L.scaleConstant ∧
      (∀ j p i, fpc j p i ∈ L.scaledList) ∧ (∀ j i i', aij j i i' ∈ L.scaledList) ∧
      (∀ j l i, eli j l i ∈ L.scaledList) ∧ (∀ j l l' l'', elll j l l' l'' ∈ L.scaledList) ∧
      ∀ i j l, (∀ M : Fin S.dim → ℝ, (∀ i', M i' ∈ divisibleValueGroup S.residueField ∧ L.minScale ≤ M i') → cst i j l ∈ S.valuationRingScaledHenselization M) ∧
        ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq → (L.requiredConstants : Set Ω) ⊆ Bq → cst i j l ∈ S.subringScaledHenselization Bq (S.constExponent L.minScale)

def IsThickTowerConclusion {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : Statement.TerminalSettingData S Ξ) (Ry : TowerChart S.frame TS.tower)
    (Dsh : Fin TS.ρ → Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks)) : Prop :=
  Ry.IsTowerChart ∧ TS.baseChart.lattice ≤ Ry.lattice ∧ TS.baseChart.residueField ≤ Ry.residueField ∧ (∀ p, TS.baseChart.normalizedCoord p ∈ Ry.stageRing TS.tower.numBlocks) ∧
    (∀ i, TS.frame.frameExponent i ∈ Ry.lattice) ∧
    ∀ i, Dsh i ∈ Ry.logDerivations ∧
      (∀ (p : TS.tower.Index) (s : TS.tower.stageField S.frame TS.tower.numBlocks), (s : Ω) = Ry.normalizedCoord p →
        ((Dsh i s : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) ∈ normLtOneInSubalgebra (Ry.stageRing TS.tower.numBlocks)) ∧
      (∀ (l : Fin S.frame.valueRank) (s : TS.tower.stageField S.frame TS.tower.numBlocks), (s : Ω) = Ry.monomial l →
        ∃ cq : Fin S.frame.valueRank → ℚ, Ry.exponent l = ∑ j, (cq j : ℝ) * addValReal (S.frame.valueCoord j) ∧
          (∑ j, (cq j : Ω) * TS.boundaryResidue i j) ∈ Ry.residueField ∧
          ((Dsh i s : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) / (s : Ω) - ∑ j, (cq j : Ω) * TS.boundaryResidue i j ∈ normLtOneInSubalgebra (Ry.stageRing TS.tower.numBlocks)) ∧
      (∀ (q : Fin S.frame.residueTrdeg) (s : TS.tower.stageField S.frame TS.tower.numBlocks), (s : Ω) = S.frame.residueCoord q →
        TS.coordResidue i q ∈ Ry.residueField ∧ ((Dsh i s : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) - TS.coordResidue i q ∈ normLtOneInSubalgebra (Ry.stageRing TS.tower.numBlocks))

def ExistsThickDataWithRules : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : Statement.TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ (hT : S.extendedTower = (Statement.rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock), 0 < S.denseBlockLength →
    ∀ (M C : ℝ) (zd : BlockData Ω S.denseBlockLength), M ∈ divisibleValueGroup S.residueField → (∀ j, (TS.denseBlockData j).IsCoeffBound C) →
      C ∈ divisibleValueGroup S.residueField → 0 ≤ C → (∀ i, ((-C : ℝ) : EReal) ≤ addVal (S.denseBlock i)) →
      (∀ i, zd.radius i = M - TS.adaptedExponent₁ i) → TS.denseBlockDataNoDeriv.IsValidDenseData zd → (∀ i, zd.center i ∈ henselizationField S.residueField) →
      (∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow C * x ∈ (TS.denseBlockData j).denseHenselAlgebra zd) →
      TS.τ₀ + 1 ≤ M - Statement.exponentMax TS.adaptedExponent₁ - C - 1 → 0 < M - (Statement.exponentMax TS.adaptedExponent₁ + Statement.exponentSpread TS.adaptedExponent₁ + 2 * C + 1) →
    ∀ Q : RequirementRules S.extendedTower, Q.IsAdmissible S.frame → (∀ d, (↑(Q.required S.extendedTower.numBlocks d) : Set Ω) ⊆ TS.denseBlockDataNoDeriv.denseHenselAlgebra zd) →
    ∃ (c : TowerChart S.frame S.extendedTower) (Ry : TowerChart S.frame TS.tower)
      (Dsh : Fin TS.ρ → Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks)),
      c.IsTowerChart ∧ Q.Meets c ∧ Statement.chartOfTowerSnoc hT c = TowerChart.snocOfBlockData (z := S.denseBlock) (Statement.rescaledChart Ry TS.towerShift) zd ∧ IsThickTowerConclusion TS Ry Dsh ∧
      ∀ j (a : TS.tower.stageField S.frame TS.tower.numBlocks), ((Dsh j a : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = (TS.denseBlockData j).sharpDerivationFn zd C a

def ExistsThickDataWithRulesEmptyBlock : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : Statement.TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    ∀ (hT : S.extendedTower = Statement.rescaledTower S.frame TS.tower TS.towerShift), S.denseBlockLength = 0 → ∀ (zd : BlockData Ω S.denseBlockLength) (C : ℝ),
      (∀ j, (TS.denseBlockData j).IsCoeffBound C) → C ∈ divisibleValueGroup S.residueField → 0 ≤ C →
    ∀ Q : RequirementRules S.extendedTower, Q.IsAdmissible S.frame →
    (∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow C * x ∈ (TS.denseBlockData j).denseHenselAlgebra zd) ∧
    ∃ (c : TowerChart S.frame S.extendedTower) (Ry : TowerChart S.frame TS.tower)
      (Dsh : Fin TS.ρ → Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks)),
      c.IsTowerChart ∧ Q.Meets c ∧ Statement.chartOfTowerEq hT c = Statement.rescaledChart Ry TS.towerShift ∧ IsThickTowerConclusion TS Ry Dsh ∧
      ∀ j (a : TS.tower.stageField S.frame TS.tower.numBlocks), ((Dsh j a : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = (TS.denseBlockData j).sharpDerivationFn zd C a

def TerminalIntegralElementsMemIntegers : Prop :=
  ∀ (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] [Fintype Ξ] (TS : Statement.TerminalSettingData S Ξ), TS.IsTerminalSettingData →
    (∀ j (a : algClosureInCompletion S.residueField), ((TS.residueFrameDeriv j a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a) →
    ∀ j, (∀ l, TS.toCoordData.boundaryLogCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) l ∈ normLeOneIn (algClosureInCompletion S.residueField)) ∧
      (∀ q, TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q ∈ normLeOneIn (algClosureInCompletion S.residueField)) ∧
      (∀ i, TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i ∈ normLeOneIn (algClosureInCompletion S.residueField)) ∧ (∀ l l', TS.adaptedConnMatrix₂ j l l' ∈ normLeOneIn (algClosureInCompletion S.residueField))

end Foliation.AllRanks.Local.TerminalCase
