import Foliation.Curves.LocalToGlobal.HenselChartStatements
import Foliation.Curves.LocalToGlobal.DerivationBasisStatement
import Foliation.Curves.Local.Uniformization.EnlargeResidueField

universe u

namespace Foliation.Statement

open Curves.LocalToGlobal StrictHenselianSetting Curves.Local.Derivations Curves.Local.ThickTowers Curves.Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

structure IsStandardLocalSetting (S : StrictHenselianSetting k Ω E) : Prop where
  charZero : CharZero k
  frame_standard : IsStandardFramedSetup S.residueField S.frame
  extendedTower_spec : IsMaxThickTowerWithDenseBlock S.residueField S.frame S.thickTower S.denseBlock S.extendedTower
  isAlgClosed : IsAlgClosed E
  isAlgebraic : Algebra.IsAlgebraic S.functionField E
  functionField_fg : S.functionField.FG
  affineRing_le : (S.affineRing : Set E) ⊆ S.functionField
  affineRing_fg : S.affineRing.FG
  affineRing_fraction : ∀ x ∈ S.functionField, ∃ a ∈ S.affineRing, ∃ b ∈ S.affineRing, b ≠ 0 ∧ x = a / b
  centrePrime_isPrime : S.centrePrime.IsPrime
  localRing_eq : (S.localRing : Set E) = {z | ∃ a b : S.affineRing, b ∉ S.centrePrime ∧ z = (a : E) / (b : E)}
  localRing_normal : IsIntegrallyClosed S.localRing
  localRing_dim : ringKrullDim S.localRing = S.dim
  residueMap_mem : ∀ h ∈ S.localRing, S.residueMap h ∈ S.residueField
  residueMap_surj : ∀ a ∈ S.residueField, ∃ h ∈ S.localRing, S.residueMap h = a
  residueMap_add : ∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a + b) = S.residueMap a + S.residueMap b
  residueMap_mul : ∀ a ∈ S.localRing, ∀ b ∈ S.localRing, S.residueMap (a * b) = S.residueMap a * S.residueMap b
  residueMap_algebraMap : ∀ c : k, S.residueMap (algebraMap k E c) = algebraMap k Ω c
  residueMap_eq_zero_iff : ∀ h ∈ S.localRing, S.residueMap h = 0 ↔ (h = 0 ∨ h⁻¹ ∉ S.localRing)
  numRoots_le : S.numRoots ≤ S.dim

  rootDegree_eq_one : S.rootDegree = 1
  kummerNormalization_eq_localRing : S.kummerNormalization = S.localRing
  regularParams_mem : ∀ i, S.regularParams i ∈ S.kummerNormalization
  kummerNormalization_regular : ∃ _ : IsRegularLocalRing S.kummerNormalization,
    Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = IsLocalRing.maximalIdeal S.kummerNormalization ∧
    ringKrullDim S.kummerNormalization = S.dim
  residueEval_mem_residueField : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField
  kummerNormalization_le : S.kummerNormalization ≤ S.strictHenselization
  strictHenselization_henselian : IsHenselianLocalAt S.strictHenselization S.residueEvalKernel
  strictHenselization_indEtale : ∃ h : S.kummerNormalization ≤ S.strictHenselization,
    @Algebra.LocalIndEtale S.kummerNormalization S.strictHenselization _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra
  residueEval_add : ∀ a ∈ S.strictHenselization, ∀ b ∈ S.strictHenselization, S.residueEval (a + b) = S.residueEval a + S.residueEval b
  residueEval_mul : ∀ a ∈ S.strictHenselization, ∀ b ∈ S.strictHenselization, S.residueEval (a * b) = S.residueEval a * S.residueEval b
  residueEval_algebraMap : ∀ c : k, S.residueEval (algebraMap k E c) = algebraMap k Ω c
  residueEval_mem : ∀ h ∈ S.strictHenselization, S.residueEval h ∈ algClosureInCompletion S.residueField
  residueEval_surj : ∀ a ∈ algClosureInCompletion S.residueField, ∃ h ∈ S.strictHenselization, S.residueEval h = a
  residueEval_eq_residueMap : ∀ h ∈ S.localRing, S.residueEval h = S.residueMap h
  residueCoordLift_fraction : ∀ p : S.CoordIndex, ∃ a b : S.affineRing, a ∉ S.centrePrime ∧ b ∉ S.centrePrime ∧ S.residueCoordLift p = (a : E) / (b : E)
  residueMap_residueCoordLift : ∀ p : S.CoordIndex, S.residueMap (S.residueCoordLift p) = S.residueCoord p
  residueValuation_nonneg_of_mem_affineRing : ∀ h ∈ S.affineRing, 0 ≤ S.residueValuation h

def LocalSettingIsStandard (S : StrictHenselianSetting k Ω E) : Prop := IsStandardLocalSetting S

def HenselizationCoefficientField : Prop := ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → CoefficientFieldLifts S

def ResidueLiftsEssentiallyEtale : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S →
    ∃ h : localizationAt (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) S.residueEvalKernel ≤ S.localRing,
      @Algebra.EssentiallyEtale (localizationAt (Algebra.adjoin k ((S.liftField : Set E) ∪ Set.range S.regularParams)) S.residueEvalKernel) S.localRing _ _
        (Subalgebra.inclusion h).toRingHom.toAlgebra

def ScaledRingsLocalHenselian : Prop := ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ValuationRingPreimageHenselian S

def HenselianElementsInScaledRings : Prop := ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → MemScaledHenselizationForLargeExponents S

def ScaledRingsPassDown : Prop := ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ScaledHenselizationPassesDown S

def TowerDerivationsBoundedOnCharts : Prop := ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ChartDerivationLatticeBasis S.residueField S.frame → Curves.LocalToGlobal.TowerDerivationsBoundedOnCharts S

def TowerChartRegular : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → MonomialExpansionFacts S.residueField S.frame → ChartRingsRegularHenselisation S.residueField S.frame → ChartDerivationLatticeBasis S.residueField S.frame → ChartScaledHenselizationIsRegular S

def TowerChartEnlargeResidueField : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ChartDerivationLatticeBasis S.residueField S.frame →
    ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ kap2 : IntermediateField k Ω, Curves.Local.Uniformization.IsResidueFieldEnlargement c kap2 →
      ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
        S.chartScaledHenselization c M ≤ S.chartScaledHenselization (Curves.Local.Uniformization.chartWithResidueField c kap2) M ∧
        S.chartLogDerivations c M ⊆ S.chartLogDerivations (Curves.Local.Uniformization.chartWithResidueField c kap2) M

def TowerChartEvaluationKernel : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → MonomialExpansionFacts S.residueField S.frame → ChartRingsRegularHenselisation S.residueField S.frame → ChartDerivationLatticeBasis S.residueField S.frame →
    ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
      (∀ x ∈ S.chartScaledHenselization c M, x ∈ S.strictHenselization ∧ S.residueEval x ∈ c.stageRing S.extendedTower.numBlocks) ∧
      (∀ a ∈ c.stageRing S.extendedTower.numBlocks, ∃ x ∈ S.chartScaledHenselization c M, S.residueEval x = a) ∧
      ∀ x : S.chartScaledHenselization c M, S.residueEval (x : E) = 0 ↔ x ∈ S.scaledParamIdeal (S.chartScaledHenselization c M) M

def IsLogDerivationOfSetting (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : Prop :=
  (∀ h ∈ S.localRing, X h ∈ S.localRing) ∧ ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.localRing, X (S.regularParams i) = S.regularParams i * g

noncomputable def derivCoordCoeff (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : S.CoordIndex → E
  | .inl i => X (S.monomialCoordLift i) / S.monomialCoordLift i
  | .inr (.inl j) => X (S.transcendentalCoordLift j)
  | .inr (.inr p) => X (S.towerCoordLift p)

noncomputable def derivParamLogCoeff (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (i : Fin S.dim) : E := X (S.regularParams i) / S.regularParams i
noncomputable def derivParam (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (l : Fin S.dim) : E := X (S.regularParams l)
noncomputable def derivParamLogResidue (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (i : Fin S.dim) : Ω := S.residueEval (derivParamLogCoeff S X i)
noncomputable def derivParamResidue (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (l : Fin S.dim) : Ω := S.residueEval (derivParam S X l)

noncomputable def residueDerivation (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField) :=
  ∑ p, toAlgClosureInCompletion S.residueField (S.residueEval (derivCoordCoeff S X p)) • S.coordDerivation p

noncomputable def monomialLogDerivative (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (Mi : ℝ) : Ω :=
  derivationToFun (residueDerivation S X) (S.frame.valuePow Mi) / S.frame.valuePow Mi

def HasCoefficientExpansions (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E) : Prop :=
  (∀ p, derivCoordCoeff S X p = S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)) + ∑ i, S.regularParams i * fpc p i) ∧
  (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → derivParamLogCoeff S X i = S.residueEvalInv (derivParamLogResidue S X i) + ∑ j, S.regularParams j * aij i j) ∧
  (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → derivParam S X l = S.residueEvalInv (derivParamResidue S X l) +
    (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then Bco l l' * S.regularParams l' else 0) +
    (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * eli l i else 0) +
    ∑ l' : Fin S.dim, ∑ l'' : Fin S.dim,
      if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * elll l l' l'' else 0) ∧
  (∀ p i, fpc p i ∈ S.strictHenselization) ∧ (∀ i j, aij i j ∈ S.strictHenselization) ∧ (∀ l i, eli l i ∈ S.strictHenselization) ∧
  (∀ l l' l'', elll l l' l'' ∈ S.strictHenselization) ∧ ∀ l l', Bco l l' ∈ S.liftFieldAlgClosure

def coeffListBeforeScaling (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E) : Set E :=
  {h | (∃ p, h = S.residueEvalInv (S.residueEval (derivCoordCoeff S X p))) ∨ (∃ p i, h = fpc p i) ∨
    (∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ h = S.residueEvalInv (derivParamLogResidue S X i)) ∨ (∃ i j, h = aij i j) ∨
    (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ h = S.residueEvalInv (derivParamResidue S X l)) ∨ (∃ l l', h = Bco l l') ∨
    (∃ l i, h = eli l i) ∨ (∃ l l' l'', h = elll l l' l'')}

def FrameDerivationsExist : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S →
    DualDerivationsExist S ∧
    (∀ h ∈ S.strictHenselization, ∃ c : Fin S.dim → E, (∀ i, c i ∈ S.strictHenselization) ∧ h = S.residueEvalInv (S.residueEval h) + ∑ i, S.regularParams i * c i) ∧
    ∀ X : Derivation k E E, IsLogDerivationOfSetting S X → (∀ h ∈ S.localRing, S.residueEval h = 0 → S.residueEval (X h) = 0) →
      ∀ h ∈ S.localRing, S.residueEval (X h) = derivationToFun (residueDerivation S X) (S.residueEval h)

noncomputable def principalPart (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (Bco : Fin S.dim → Fin S.dim → E)
    (Mv : Fin S.dim → ℝ) : Derivation k E E :=
  (∑ p : S.CoordIndex, S.residueEvalInv (S.residueEval (derivCoordCoeff S X p)) • S.coordDerivationScaled Mv p) +
  (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then
      ((S.residueEvalInv (derivParamLogResidue S X i) - S.residueEvalInv (monomialLogDerivative S X (Mv i))) * S.scaledParam Mv i) • S.scaledParamDerivation Mv i
    else 0) +
  ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
      (S.liftedMonomial (-(Mv l)) * S.residueEvalInv (derivParamResidue S X l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
          S.liftedMonomial (Mv l' - Mv l) * Bco l l' * S.scaledParam Mv l' else 0) -
        S.residueEvalInv (monomialLogDerivative S X (Mv l)) * S.scaledParam Mv l) • S.scaledParamDerivation Mv l
    else 0

def TowerChartHypotheses (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E)
    (Bco eli : Fin S.dim → Fin S.dim → E) (elll : Fin S.dim → Fin S.dim → Fin S.dim → E) (C M0 : ℝ) (Cq : Ω → ℝ)
    (c : TowerChart S.frame S.extendedTower) (M : ℝ) (Mv : Fin S.dim → ℝ) : Prop :=
  c.IsTowerChart ∧ S.IsCentreBoundAdmissible Cq ∧ S.ChartMeetsDynamicRequirements Cq c ∧
  C ∈ divisibleValueGroup S.residueField ∧ 0 ≤ C ∧ M0 ∈ divisibleValueGroup S.residueField ∧ 0 ≤ M0 ∧ M ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M ∧
  C ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧ M ∈ c.lattice ∧ M / 2 ∈ c.lattice ∧
  S.frame.valuePow C ∈ c.stageRing 0 ∧ S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 ∧ S.frame.valuePow (M / 2) ∈ c.stageRing 0 ∧
  (∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0) ∧
  (∀ i, Mv i ∈ c.lattice ∧ S.frame.valuePow (Mv i) ∈ c.stageRing 0 ∧ S.frame.valuePow (Mv i - M0) ∈ c.stageRing 0) ∧
  (∀ h ∈ coeffListBeforeScaling S X fpc aij Bco eli elll, S.liftedMonomial C * h ∈ S.chartScaledHenselization c Mv)

def PrincipalPartApproximation : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ∀ X : Derivation k E E, IsLogDerivationOfSetting S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M : ℝ) (Mv : Fin S.dim → ℝ),
      (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → Mv i = 2 * M) →
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → Mv l = M ∨ Mv l = 3 * M / 2) →
      TowerChartHypotheses S X fpc aij Bco eli elll C M0 Cq c M Mv →
      MemMonomialMulLogDerivations (S.chartScaledHenselization c Mv) (S.chartBoundary c Mv) (S.liftedMonomial (M / 2 - C - S.centreBound Cq c.dataPairs)) (X - principalPart S X Bco Mv)

noncomputable def minParamResidueValuation (S : StrictHenselianSetting k Ω E) (X : Derivation k E E) : EReal :=
  ⨅ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then addVal (derivParamResidue S X l) else ⊤

def NonTangentialCaseScaledDerivation : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ∀ X : Derivation k E E, IsLogDerivationOfSetting S X →
    ∀ (fpc : S.CoordIndex → Fin S.dim → E) (aij : Fin S.dim → Fin S.dim → E) (Bco eli : Fin S.dim → Fin S.dim → E)
      (elll : Fin S.dim → Fin S.dim → Fin S.dim → E), HasCoefficientExpansions S X fpc aij Bco eli elll →
    ∀ (C M0 : ℝ) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (M : ℝ),
      (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ derivParamResidue S X l ≠ 0) →
      TowerChartHypotheses S X fpc aij Bco eli elll C M0 Cq c M (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) →
      (∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → derivParamResidue S X l ≠ 0 →
        c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (derivParamResidue S X l)) (derivParamResidue S X l) ∧
        S.frame.valuePow (addValReal (derivParamResidue S X l) - (minParamResidueValuation S X).toReal) ∈ c.stageRing 0) →
      0 < M → (minParamResidueValuation S X).toReal + C + S.centreBound Cq c.dataPairs < M →
      S.frame.valuePow (M - (minParamResidueValuation S X).toReal - C - S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 →
      (minParamResidueValuation S X).toReal - M ∈ c.lattice ∧
      MemMonomialMulLogDerivations (S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M))
        (S.chartBoundary c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M)) (S.liftedMonomial ((minParamResidueValuation S X).toReal - M)) X ∧
      ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → derivParamResidue S X l ≠ 0 → addValReal (derivParamResidue S X l) = (minParamResidueValuation S X).toReal →
        S.liftedMonomial (M - (minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l) ∈
                         S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) ∧
        S.liftedMonomial (M - (minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l) ≠ 0 ∧
        (S.liftedMonomial (M - (minParamResidueValuation S X).toReal) * X (S.scaledParam (fun i => if (i : ℕ) < S.numRoots then 2 * M else M) l))⁻¹ ∈
                         S.chartScaledHenselization c (fun i => if (i : ℕ) < S.numRoots then 2 * M else M)

def MonomialUnitFactorization : Prop :=
  ∀ S : StrictHenselianSetting k Ω E, IsStandardLocalSetting S → ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart →
    ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice ∧ S.frame.valuePow (M i) ∈ c.stageRing 0) →
    ∀ s ∈ S.strictHenselization, S.residueEval s ≠ 0 → s / S.residueEvalInv (S.residueEval s) ∈ S.chartScaledHenselization c M →
      c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (S.residueEval s)) (S.residueEval s) →
      s / S.residueEvalInv (S.residueEval s) - 1 ∈ S.scaledParamIdealSet (S.chartScaledHenselization c M) M ∧
        ∃ v ∈ S.chartScaledHenselization c M, v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c M ∧ s = v * S.liftedMonomial (addValReal (S.residueEval s))

def ExponentSemigroupShift : Prop :=
  ∀ {r n : ℕ} (gam : Fin r → ℝ), LinearIndependent ℤ gam → ∀ (e : Fin n → ℝ),
    (∀ j, e j ∈ AddSubmonoid.closure (Set.range gam)) →
    (∀ i, gam i ∈ Submodule.span ℚ (Set.range e)) →
    ∀ ga : ℝ, ga - ∑ j, e j ∈ AddSubmonoid.closure (Set.range gam) →
      ga - ∑ i, gam i ∈ AddSubmonoid.closure (Set.range gam)

end Foliation.Statement
