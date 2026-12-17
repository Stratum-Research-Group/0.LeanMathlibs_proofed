import Foliation.AllRanks.Local.TerminalCase.Statement.CoordinateData
import Foliation.AllRanks.Local.TowerCharts.TowerChartDefs
import Foliation.AllRanks.Local.DenseDecomposition.DenseCoordinateDerivativeExpansionStatement
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleDefs

universe u

namespace Foliation.AllRanks.Local.TerminalCase.Statement

open Curves.Local.Derivations Curves.Local.ThickTowers Foliation.AllRanks.Local.DenseDecomposition DenseDecomposition Local.Statement Splitting Curves.LocalToGlobal StrictHenselianSetting GradedData RuleLists TowerCharts Foliation.Statement Matrix

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def TerminalTowerConclusion {K : IntermediateField k Ω} (F : MonomialFrame K) (ρ : ℕ) (gam : Fin ρ → ℝ) (D0 : Fin ρ → Derivation k Ω Ω)
    (abar : Fin ρ → Fin F.valueRank → Ω) (bbar : Fin ρ → Fin F.residueTrdeg → Ω) (T : BlockTower Ω) (g : T.Index → ℝ) (τ₀ η₀ : ℝ) : Prop :=
  T.IsMaximalThick F ∧
    (∀ p, g p ∈ AddSubmonoid.closure (Set.range gam) ∧ F.valuePow (-(g p)) * T.elemAt p ∈ K) ∧
    0 < τ₀ ∧ τ₀ ≤ 1 ∧ 0 < η₀ ∧
    ∀ R0 : TowerChart F T, R0.IsTowerChart → R0.totalGap < ((η₀ : ℝ) : EReal) →
    ∀ Dsh : Fin ρ → Derivation k (T.stageField F T.numBlocks) (T.stageField F T.numBlocks),
      (∀ i, ((τ₀ + 1 : ℝ) : EReal) ≤
        derivationOrderOn (T.stageField F T.numBlocks) (fun h => F.valuePow (gam i) * D0 i h - (Dsh i h : Ω))) →
    ∀ Q : RequirementRules T, Q.IsAdmissible F →
    ∃ R : TowerChart F T, R.IsTowerChart ∧ Q.Meets R ∧
      R0.lattice ≤ R.lattice ∧ R0.residueField ≤ R.residueField ∧ (∀ p, R0.normalizedCoord p ∈ R.stageRing T.numBlocks) ∧ (∀ i, gam i ∈ R.lattice) ∧
      ∀ i, Dsh i ∈ R.logDerivations ∧
        (∀ (p : T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = R.normalizedCoord p → ((Dsh i s : T.stageField F T.numBlocks) : Ω) ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
        (∀ (l : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = R.monomial l →
          ∃ cq : Fin F.valueRank → ℚ, R.exponent l = ∑ j, (cq j : ℝ) * addValReal (F.valueCoord j) ∧
            (∑ j, (cq j : Ω) * abar i j) ∈ R.residueField ∧
            ((Dsh i s : T.stageField F T.numBlocks) : Ω) / (s : Ω) - ∑ j, (cq j : Ω) * abar i j ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks)) ∧
        (∀ (q : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord q →
          bbar i q ∈ R.residueField ∧ ((Dsh i s : T.stageField F T.numBlocks) : Ω) - bbar i q ∈ normLtOneInSubalgebra (R.stageRing T.numBlocks))

structure TerminalSettingData (S : StrictHenselianSetting k Ω E) (Ξ : Type) [AddCommGroup Ξ] where
  ρ : ℕ
  anchor : Fin ρ → Derivation k Ω Ω
  structConst : Fin ρ → Fin ρ → Fin ρ → Ω
  boundaryCoeff : Fin ρ → Fin S.numRoots → Ω

  connMatrix₁ : Fin ρ → Matrix (Fin S.denseBlockLength) (Fin S.denseBlockLength) Ω

  connMatrix₂ : Fin ρ → Matrix (Fin (S.dim - S.numRoots)) (Fin (S.dim - S.numRoots)) Ω
  decomp₁ : TurrittinDecomp (⟨S.denseBlockLength, connMatrix₁⟩ : AlgebroidModule (⟨ρ, S.numRoots, anchor, structConst, boundaryCoeff⟩ : AlgebroidData k Ω))
  decomp₂ : TurrittinDecomp (⟨S.dim - S.numRoots, connMatrix₂⟩ : AlgebroidModule (⟨ρ, S.numRoots, anchor, structConst, boundaryCoeff⟩ : AlgebroidData k Ω))
  degree : Fin ρ → Ξ
  degreeModule₂ : Fin (S.dim - S.numRoots) → Ξ

  frame : TerminalFrame (⟨⟨ρ, S.numRoots, anchor, structConst, boundaryCoeff⟩, ⟨S.denseBlockLength, connMatrix₁⟩, ⟨S.dim - S.numRoots, connMatrix₂⟩, decomp₁, decomp₂, degree, degreeModule₂⟩ : TerminalCoordData k Ω Ξ)

  adaptedExponent₁ : Fin S.denseBlockLength → ℝ
  adaptedExponent₂ : Fin (S.dim - S.numRoots) → ℝ

  tower : BlockTower Ω
  towerShift : tower.Index → ℝ
  τ₀ : ℝ
  η₀ : ℝ
  boundaryResidue : Fin ρ → Fin S.frame.valueRank → Ω
  coordResidue : Fin ρ → Fin S.frame.residueTrdeg → Ω

  baseChart : TowerChart S.frame tower

  foliation : Submodule S.functionField (Derivation k S.functionField S.functionField)

  derivBasis : Fin ρ → Derivation k E E
  derivDegree : Fin ρ → Fin S.dim → ℤ

  completionDegree : Fin (S.dim - S.numRoots) → Fin S.dim → ℤ

  grading : (Fin S.dim → ℤ) →+ Ξ

  frameLift : Matrix (Fin ρ) (Fin ρ) E

def boundaryParam (S : StrictHenselianSetting k Ω E) (i : Fin S.numRoots) : E := boundaryNat S i

def completionParam (S : StrictHenselianSetting k Ω E) (l : Fin (S.dim - S.numRoots)) : E := boundaryNat S (S.numRoots + l)

def chartOfTowerEq {S : StrictHenselianSetting k Ω E} {T : BlockTower Ω} (hT : S.extendedTower = T) (c : TowerChart S.frame S.extendedTower) : TowerChart S.frame T := hT ▸ c

def chartOfTowerSnoc {S : StrictHenselianSetting k Ω E} {T : BlockTower Ω} (hT : S.extendedTower = T.snoc S.denseBlock) (c : TowerChart S.frame S.extendedTower) : TowerChart S.frame (T.snoc S.denseBlock) :=
  hT ▸ c

namespace TerminalSettingData

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ)

def toCoordData : TerminalCoordData k Ω Ξ :=
  ⟨⟨TS.ρ, S.numRoots, TS.anchor, TS.structConst, TS.boundaryCoeff⟩, ⟨S.denseBlockLength, TS.connMatrix₁⟩, ⟨S.dim - S.numRoots, TS.connMatrix₂⟩, TS.decomp₁, TS.decomp₂, TS.degree, TS.degreeModule₂⟩

noncomputable def adaptedExponent₂AbsMax : ℝ := ⨆ l, |TS.adaptedExponent₂ l|

noncomputable def frameDeriv (j : Fin TS.ρ) : Derivation k E E := S.liftedMonomial (TS.frame.frameExponent j) • ∑ l, TS.frameLift j l • TS.derivBasis l

noncomputable def residueFrameDeriv (j : Fin TS.ρ) : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField) := by
  classical exact
  if h : ∃ θ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField), ∀ a : algClosureInCompletion S.residueField, ((θ a : algClosureInCompletion S.residueField) : Ω) = TS.frame.scaledFrameAnchor S.frame j a
  then h.choose else 0

noncomputable def rescaledBaseChart : TowerChart S.frame (rescaledTower S.frame TS.tower TS.towerShift) := rescaledChart TS.baseChart TS.towerShift

noncomputable def denseBlockData (j : Fin TS.ρ) : Curves.Local.NormalModule.DenseBlockData S.frame := ⟨TS.residueFrameDeriv j, rescaledTower S.frame TS.tower TS.towerShift, S.denseBlockLength, S.denseBlock, TS.rescaledBaseChart⟩

noncomputable def denseBlockDataNoDeriv : Curves.Local.NormalModule.DenseBlockData S.frame := ⟨0, rescaledTower S.frame TS.tower TS.towerShift, S.denseBlockLength, S.denseBlock, TS.rescaledBaseChart⟩

noncomputable def dzPreimage (l : Fin S.denseBlockLength) : Curves.Local.NormalModule.DerivationDual k (algClosureInCompletion S.residueField) Ω := TS.denseBlockDataNoDeriv.liftToNormal (TS.denseBlockDataNoDeriv.relativeDifferentialDense l)

noncomputable def adaptedConnMatrix₁ (j : Fin TS.ρ) : Matrix (Fin S.denseBlockLength) (Fin S.denseBlockLength) Ω :=
  Statement.gaugeTransform (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₁.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) (monomialDiagonal S.frame TS.adaptedExponent₁)

noncomputable def adaptedConnMatrix₂ (j : Fin TS.ρ) : Matrix (Fin (S.dim - S.numRoots)) (Fin (S.dim - S.numRoots)) Ω :=
  Statement.gaugeTransform (TS.frame.scaledFrameAnchor S.frame j) (TS.toCoordData.module₂.connMatrixAt (TS.frame.scaledFrameMatrix S.frame j)) (monomialDiagonal S.frame TS.adaptedExponent₂)

noncomputable def chartExponents (M' : ℝ) (i : Fin S.dim) : ℝ :=
  if h : (i : ℕ) < S.numRoots then 2 * M' else M' - TS.adaptedExponent₂ ⟨(i : ℕ) - S.numRoots, by have := i.isLt; omega⟩

structure IsTerminalSettingData : Prop where
  isStdG : IsGradedStandard S

  isTerminalData : TS.toCoordData.IsTerminalData S.frame

  isTerminalFrame : TS.frame.IsTerminalFrame S.frame

  terminalTower_spec : RescaledDerivationData S.frame TS.ρ TS.frame.frameExponent TS.frame.frameAnchor TS.boundaryResidue TS.coordResidue ∧
                    TerminalTowerConclusion S.frame TS.ρ TS.frame.frameExponent TS.frame.frameAnchor TS.boundaryResidue TS.coordResidue TS.tower TS.towerShift TS.τ₀ TS.η₀

  tower_eq_rescaled : S.thickTower = rescaledTower S.frame TS.tower TS.towerShift

  baseChart_spec : TS.baseChart.IsTowerChart ∧ TS.baseChart.totalGap < ((min TS.η₀ 1 : ℝ) : EReal) ∧ (∀ i, TS.frame.frameExponent i ∈ TS.baseChart.lattice) ∧
                ∀ p, S.frame.valuePow (-(TS.towerShift p)) * TS.baseChart.center p ∈ henselizationField S.residueField

  denseBlock_derivationFree : IsStandardDenseData TS.denseBlockDataNoDeriv

  connection₁_spec : ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) (hext : Curves.Local.NormalModule.ExtendsDerivation Dj (TS.anchor j)),
    ∀ a, Curves.Local.NormalModule.lieDeriv hext (TS.dzPreimage a) = ∑ b, TS.connMatrix₁ j a b • TS.dzPreimage b

  connection₂_spec : ∀ j l, ∃ b : Fin (S.dim - S.numRoots) → E, (∀ l', b l' ∈ S.kummerNormalization) ∧
    InSqAddBoundaryIdeal S S.regularParams (TS.derivBasis j (completionParam S l) - ∑ l', b l' * completionParam S l') ∧ ∀ l', S.residueEval (b l') = TS.connMatrix₂ j l l'

  adaptedExponent₁_mem_divisibleValueGroup : ∀ i, TS.adaptedExponent₁ i ∈ divisibleValueGroup S.residueField
  adaptedExponent₂_mem_divisibleValueGroup : ∀ l, TS.adaptedExponent₂ l ∈ divisibleValueGroup S.residueField
  adaptedConnMatrix₁_integral : ∀ j, IsIntegralMatrix (TS.adaptedConnMatrix₁ j)
  adaptedConnMatrix₂_integral : ∀ j, IsIntegralMatrix (TS.adaptedConnMatrix₂ j)

  derivBasis_mem : ∀ j, TS.derivBasis j ∈ RationalCharts.extendedFoliation S.functionField TS.foliation ∧ IsLogDerivation S (TS.derivBasis j)
  derivBasis_spans : ∀ Y : Derivation k E E, Y ∈ RationalCharts.extendedFoliation S.functionField TS.foliation → IsLogDerivation S Y →
    ∃ c : Fin TS.ρ → E, (∀ j, c j ∈ S.kummerNormalization) ∧ Y = ∑ j, c j • TS.derivBasis j
  derivBasis_linearIndependent : ∀ c : Fin TS.ρ → E, ∑ j, c j • TS.derivBasis j = 0 → ∀ j, c j = 0

  grading_eq_zero_iff : ∀ a, TS.grading a = 0 ↔ boundaryMonomial S a ∈ S.functionField
  grading_surjective : Function.Surjective TS.grading
  derivBasis_homogeneous : ∀ j, IsHomogeneousDerivation S (TS.derivDegree j) (TS.derivBasis j) ∧ TS.degree j = TS.grading (TS.derivDegree j)
  completionParam_homogeneous : ∀ l, IsHomogeneousOfDegree S (TS.completionDegree l) (completionParam S l) ∧ TS.degreeModule₂ l = TS.grading (TS.completionDegree l)

  anchor_eq_ev : ∀ j, ∀ w ∈ S.kummerNormalization, TS.derivBasis j w ∈ S.kummerNormalization ∧ TS.anchor j (S.residueEval w) = S.residueEval (TS.derivBasis j w)
  structConst_eq_ev : ∀ a b, ∃ c : Fin TS.ρ → E, (∀ m, c m ∈ S.kummerNormalization) ∧ ⁅TS.derivBasis a, TS.derivBasis b⁆ = ∑ m, c m • TS.derivBasis m ∧
    ∀ m, S.residueEval (c m) = TS.structConst a b m
  boundaryCoeff_eq_ev : ∀ a (i : Fin S.numRoots), S.residueEval (TS.derivBasis a (boundaryParam S i) / boundaryParam S i) = TS.boundaryCoeff a i

  frameLift_ev : ∀ j l, TS.frameLift j l ∈ S.localRing ∧ S.residueEval (TS.frameLift j l) = TS.frame.frameMatrix j l ∧ (TS.frame.frameMatrix j l = 0 → TS.frameLift j l = 0)
  frameLift_det_inv_mem : TS.frameLift.det ≠ 0 ∧ (TS.frameLift.det)⁻¹ ∈ S.localRing

end TerminalSettingData

noncomputable def normalizationInParams (S : StrictHenselianSetting k Ω E) : Subalgebra k E :=
  (integralClosure S.affineRing E).restrictScalars k ⊓
    ((IntermediateField.adjoin S.functionField (Set.range S.regularParams)).restrictScalars k).toSubalgebra

noncomputable def adjoinInverse (B : Subalgebra k E) (g : E) : Subalgebra k E := Algebra.adjoin k ((B : Set E) ∪ {g⁻¹})

def boundaryParamSet (S : StrictHenselianSetting k Ω E) : Set E := {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i}

noncomputable def derivFrame (S : StrictHenselianSetting k Ω E) : S.CoordIndex ⊕ Fin S.dim → Derivation k E E
  | .inl p => S.coordDerivationLift p
  | .inr i => if (i : ℕ) < S.numRoots then S.regularParams i • S.scaledParamDerivation (fun _ => 0) i else S.scaledParamDerivation (fun _ => 0) i

noncomputable def liftedPolynomialRing (S : StrictHenselianSetting k Ω E) : Subalgebra k E :=
  Algebra.adjoin k (Set.range S.monomialCoordLift ∪ Set.range (fun i => (S.monomialCoordLift i)⁻¹) ∪ Set.range S.transcendentalCoordLift ∪ Set.range S.towerCoordLift ∪
    Set.range S.regularParams)

noncomputable def chartAwayFromBoundary (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  adjoinInverse (S.chartScaledHenselization c M) (∏ i, S.chartMonomialCoord c i)

def chartMaxIdeal (R : Subalgebra k E) (S : StrictHenselianSetting k Ω E) : Set E := {w | w ∈ R ∧ ‖S.residueEval w‖ < 1}

noncomputable def chartBoundary (S : StrictHenselianSetting k Ω E) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) :
    Fin S.frame.valueRank ⊕ Fin S.numRoots → S.chartScaledHenselization c M :=
  Sum.elim (fun i => toSubalgebraOrZero _ (S.chartMonomialCoord c i)) (fun i => toSubalgebraOrZero _ (scaledBoundaryNat S M i))

def IsSaturatingElement {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) (g : E) : Prop :=
  MemRingOutsidePrime S g ∧ liftedPolynomialRing S ≤ adjoinInverse (normalizationInParams S) g ∧
    (∀ j l, TS.frameLift j l ∈ adjoinInverse S.affineRing g) ∧ (TS.frameLift.det)⁻¹ ∈ adjoinInverse S.affineRing g ∧
    (∀ j, TS.derivBasis j ∈ logDerivations (adjoinInverse (normalizationInParams S) g) (boundaryParamSet S)) ∧
    ∀ c : Fin TS.ρ → E, (∑ j, c j • TS.derivBasis j) ∈ logDerivations (adjoinInverse (normalizationInParams S) g) (boundaryParamSet S) → ∀ j, c j ∈ adjoinInverse (normalizationInParams S) g

structure TerminalChartData {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] (TS : TerminalSettingData S Ξ) where
  denseExponent : ℝ
  denseCentres : BlockData Ω S.denseBlockLength
  chart : TowerChart S.frame S.extendedTower
  completionExponent : ℝ
  ruleList : TowerChartList S
  dynamicRuleConst : Ω → ℝ

  saturatingElement : E

  frameCoeff : Fin TS.ρ → S.CoordIndex → Fin S.dim → E
  boundaryLinearCoeff : Fin TS.ρ → Fin S.dim → Fin S.dim → E
  connCoeff : Fin TS.ρ → Fin S.dim → Fin S.dim → E
  logCoeff : Fin TS.ρ → Fin S.dim → Fin S.dim → E
  quadraticCoeff : Fin TS.ρ → Fin S.dim → Fin S.dim → Fin S.dim → E

  structConst : Fin TS.ρ → Fin TS.ρ → Fin TS.ρ → E

  evalConst : ℝ

namespace TerminalChartData

variable {S : StrictHenselianSetting k Ω E} {Ξ : Type} [AddCommGroup Ξ] {TS : TerminalSettingData S Ξ} (CS : TerminalChartData TS)

noncomputable def finalChart : Subalgebra k E := S.chartScaledHenselization CS.chart (TS.chartExponents CS.completionExponent)

noncomputable def blockConst : ℝ := S.centreBound CS.dynamicRuleConst CS.chart.dataPairs

noncomputable def thickShift (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) (j : Fin TS.ρ) : ℝ :=
  (TS.denseBlockData j).thickExponentDefect (chartOfTowerSnoc hT CS.chart)

noncomputable def thickErrorExponent (σ : ℝ) : ℝ := CS.denseExponent - exponentMax TS.adaptedExponent₁ - exponentSpread TS.adaptedExponent₁ - 2 * CS.ruleList.scaleConstant - σ

noncomputable def errorExponent : ℝ := CS.completionExponent / 2 - (CS.ruleList.scaleConstant + CS.blockConst)

noncomputable def denseDrift (j : Fin TS.ρ) (i : Fin S.denseBlockLength) : Ω := (TS.denseBlockData j).normalizedEvalDerivative CS.denseCentres CS.evalConst i

noncomputable def denseConnMatrix (j : Fin TS.ρ) (i q : Fin S.denseBlockLength) : Ω := Foliation.AllRanks.Local.DenseDecomposition.denseEvalConnectionEntry (TS.denseBlockData j) CS.denseCentres CS.evalConst i q

noncomputable def denseConnMatrixRemainder (j : Fin TS.ρ) (i q : Fin S.denseBlockLength) : Ω := CS.denseConnMatrix j i q - Curves.Local.NormalModule.residueInKappa S.frame (CS.denseConnMatrix j i q)

def IsPowInMaxIdeal (N : ℝ) : Prop := IsChartExponent S CS.chart N

def ThickDataCond (cyc : TowerChart S.frame (rescaledTower S.frame TS.tower TS.towerShift)) : Prop :=
  ∃ (Ry : TowerChart S.frame TS.tower) (Dsh : Fin TS.ρ → Derivation k (TS.tower.stageField S.frame TS.tower.numBlocks) (TS.tower.stageField S.frame TS.tower.numBlocks)),
    cyc.exponent = Ry.exponent ∧ Ry.residueField ≤ CS.chart.residueField ∧
    (∀ p : TS.tower.Index, cyc.center p = S.frame.valuePow (-(TS.towerShift p)) * Ry.center p ∧ cyc.radius p = Ry.radius p - TS.towerShift p) ∧
    (∀ j (a : TS.tower.stageField S.frame TS.tower.numBlocks), ((Dsh j a : TS.tower.stageField S.frame TS.tower.numBlocks) : Ω) = (TS.denseBlockData j).sharpDerivationFn CS.denseCentres CS.ruleList.scaleConstant a) ∧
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

def DenseBlockCond (hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock) : Prop :=
  (∀ j, (TS.denseBlockData j).IsAdmissibleChart CS.ruleList.scaleConstant CS.ruleList.scaleConstant CS.denseCentres (chartOfTowerSnoc hT CS.chart)) ∧
  (∀ i, S.frame.valuePow CS.ruleList.scaleConstant * CS.denseCentres.center i ∈ (chartOfTowerSnoc hT CS.chart).restrict.stageRing (rescaledTower S.frame TS.tower TS.towerShift).numBlocks) ∧
  (∀ j i, CS.denseDrift j i = 0 ∨
    (chartOfTowerSnoc hT CS.chart).restrict.IsMonomialTimesUnit (rescaledTower S.frame TS.tower TS.towerShift).numBlocks (addValReal (CS.denseDrift j i)) (CS.denseDrift j i)) ∧
  (∀ j i q, Curves.Local.NormalModule.residueInKappa S.frame (CS.denseConnMatrix j i q) ∈ CS.chart.residueField ∧ (CS.denseConnMatrixRemainder j i q = 0 ∨
    (chartOfTowerSnoc hT CS.chart).restrict.IsMonomialTimesUnit (rescaledTower S.frame TS.tower TS.towerShift).numBlocks (addValReal (CS.denseConnMatrixRemainder j i q)) (CS.denseConnMatrixRemainder j i q))) ∧
  (∀ j, CS.IsPowInMaxIdeal (CS.thickErrorExponent (CS.thickShift hT j)) ∧ CS.IsPowInMaxIdeal (CS.denseExponent - exponentMax TS.adaptedExponent₁ - CS.ruleList.scaleConstant - CS.thickShift hT j) ∧
    CS.IsPowInMaxIdeal (CS.evalConst - 2 * CS.ruleList.scaleConstant - CS.thickShift hT j))

structure IsTerminalChart : Prop where

  denseExponent_mem_divisibleValueGroup : CS.denseExponent ∈ divisibleValueGroup S.residueField
  denseRadius_eq : ∀ i, CS.denseCentres.radius i = CS.denseExponent - TS.adaptedExponent₁ i
  denseCentres_spec : TS.denseBlockDataNoDeriv.IsValidDenseData CS.denseCentres ∧ ∀ i, CS.denseCentres.center i ∈ henselizationField S.residueField

  denseExponent_clears_denominators : ∀ j, ∀ x ∈ (TS.denseBlockData j).coeffDerivativeSet, S.frame.valuePow CS.ruleList.scaleConstant * x ∈ (TS.denseBlockData j).denseHenselAlgebra CS.denseCentres

  denseExponent_ge_tower : TS.τ₀ + 1 ≤ CS.denseExponent - exponentMax TS.adaptedExponent₁ - CS.ruleList.scaleConstant - 1

  denseExponent_large : 0 < CS.denseExponent - (exponentMax TS.adaptedExponent₁ + exponentSpread TS.adaptedExponent₁ + 2 * CS.ruleList.scaleConstant + 1)

  evalConst_spec : CS.evalConst ∈ divisibleValueGroup S.residueField ∧ CS.evalConst ∈ CS.chart.lattice ∧ 2 * CS.ruleList.scaleConstant + 1 ≤ CS.evalConst

  saturatingElement_spec : IsSaturatingElement TS CS.saturatingElement ∧ CS.saturatingElement ∈ CS.ruleList.monomialsPlus

  frameDeriv_expansion : ∀ j, HasCoefficientExpansions S (TS.frameDeriv j) (CS.frameCoeff j) (CS.boundaryLinearCoeff j) (CS.connCoeff j) (CS.logCoeff j) (CS.quadraticCoeff j) ∧
    (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Statement.derivParamResidue S (TS.frameDeriv j) l = 0) ∧
    (∀ p i, CS.frameCoeff j p i ∈ CS.ruleList.scaledList) ∧ (∀ i i', CS.boundaryLinearCoeff j i i' ∈ CS.ruleList.scaledList) ∧
    (∀ l i, CS.logCoeff j l i ∈ CS.ruleList.scaledList) ∧ (∀ l l' l'', CS.quadraticCoeff j l l' l'' ∈ CS.ruleList.scaledList)
  frameCoeff_integral : ∀ j, (∀ l, TS.toCoordData.boundaryLogCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) l ∈ CS.chart.stageRing S.extendedTower.numBlocks) ∧
    (∀ q, TS.toCoordData.transcendentalCoordCoeff S.frame (TS.frame.scaledFrameMatrix S.frame j) q ∈ CS.chart.stageRing S.extendedTower.numBlocks) ∧
    (∀ i, TS.toCoordData.algebroid.boundaryCoeffApply (TS.frame.scaledFrameMatrix S.frame j) i ∈ CS.chart.stageRing S.extendedTower.numBlocks) ∧ (∀ l l', TS.adaptedConnMatrix₂ j l l' ∈ CS.chart.stageRing S.extendedTower.numBlocks)

  structConst_spec : (∀ i j, ⁅TS.frameDeriv i, TS.frameDeriv j⁆ = ∑ l, CS.structConst i j l • TS.frameDeriv l) ∧
    ∀ i j l, (∀ M : Fin S.dim → ℝ, (∀ i', M i' ∈ divisibleValueGroup S.residueField ∧ CS.ruleList.minScale ≤ M i') → CS.structConst i j l ∈ S.valuationRingScaledHenselization M) ∧
      ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq → (CS.ruleList.requiredConstants : Set Ω) ⊆ Bq → CS.structConst i j l ∈ S.subringScaledHenselization Bq (S.constExponent CS.ruleList.minScale)

  ruleList_spec : CS.ruleList.IsValid ∧ (∀ j, (TS.denseBlockData j).IsCoeffBound CS.ruleList.scaleConstant) ∧ ∀ i, ((-CS.ruleList.scaleConstant : ℝ) : EReal) ≤ addVal (S.denseBlock i)

  tower_shape : (0 < S.denseBlockLength ∧ ∃ hT : S.extendedTower = (rescaledTower S.frame TS.tower TS.towerShift).snoc S.denseBlock, CS.DenseBlockCond hT ∧ CS.ThickDataCond (chartOfTowerSnoc hT CS.chart).restrict) ∨
    (S.denseBlockLength = 0 ∧ ∃ hT : S.extendedTower = rescaledTower S.frame TS.tower TS.towerShift, CS.ThickDataCond (chartOfTowerEq hT CS.chart))

  meetsRules : MeetsTowerChartRules S CS.ruleList CS.dynamicRuleConst CS.chart (TS.chartExponents CS.completionExponent) ∧ DnIsLeadCoeff S CS.ruleList CS.chart ∧ S.IsCentreBoundAdmissible CS.dynamicRuleConst

  completionExponent_mem_divisibleValueGroup : CS.completionExponent ∈ divisibleValueGroup S.residueField
  completionExponent_ge_listBound : CS.ruleList.minScale ≤ CS.completionExponent - TS.adaptedExponent₂AbsMax
  completionExponent_large : 3 * TS.adaptedExponent₂AbsMax + (CS.ruleList.scaleConstant + CS.blockConst) < CS.completionExponent / 2
  completionExponent_ge_weight : CS.ruleList.scaleConstant + realValuation S CS.ruleList.positiveMonomial ≤ CS.completionExponent - TS.adaptedExponent₂AbsMax

  exponents_mem_lattice : (∀ j, TS.frame.frameExponent j ∈ CS.chart.lattice) ∧ (∀ i, TS.adaptedExponent₁ i ∈ CS.chart.lattice) ∧ (∀ l, TS.adaptedExponent₂ l ∈ CS.chart.lattice) ∧
    CS.denseExponent ∈ CS.chart.lattice ∧ CS.completionExponent ∈ CS.chart.lattice ∧ CS.completionExponent / 2 ∈ CS.chart.lattice ∧ CS.ruleList.scaleConstant ∈ CS.chart.lattice ∧ CS.blockConst ∈ CS.chart.lattice

  powers_mem_maxIdeal : CS.IsPowInMaxIdeal CS.ruleList.scaleConstant ∧ (∀ q, CS.IsPowInMaxIdeal (exponentMax TS.adaptedExponent₁ - TS.adaptedExponent₁ q)) ∧
                     (∀ i q, CS.IsPowInMaxIdeal (TS.adaptedExponent₁ i - TS.adaptedExponent₁ q + exponentSpread TS.adaptedExponent₁)) ∧
                     (∀ j i, CS.denseDrift j i ≠ 0 → CS.IsPowInMaxIdeal (addValReal (CS.denseDrift j i))) ∧
                     (∀ j i q, CS.denseConnMatrixRemainder j i q ≠ 0 → CS.IsPowInMaxIdeal (addValReal (CS.denseConnMatrixRemainder j i q))) ∧
                     (∀ i, CS.IsPowInMaxIdeal (TS.chartExponents CS.completionExponent i - CS.completionExponent / 2)) ∧
                     (∀ i, CS.IsPowInMaxIdeal (TS.chartExponents CS.completionExponent i - CS.completionExponent / 2 + CS.blockConst)) ∧
                     (∀ l, CS.IsPowInMaxIdeal (CS.completionExponent / 2 + TS.adaptedExponent₂ l + CS.blockConst)) ∧
                     (∀ l l' l'', CS.IsPowInMaxIdeal (CS.completionExponent / 2 - TS.adaptedExponent₂ l' - TS.adaptedExponent₂ l'' + TS.adaptedExponent₂ l + CS.blockConst)) ∧
                     CS.IsPowInMaxIdeal CS.errorExponent

  exists_primitiveRoot : ∃ mp : ℕ, ClearsExponentDenominators S CS.chart mp ∧ ∃ ζ ∈ CS.chart.residueField, IsPrimitiveRoot ζ mp

end TerminalChartData

end Foliation.AllRanks.Local.TerminalCase.Statement
