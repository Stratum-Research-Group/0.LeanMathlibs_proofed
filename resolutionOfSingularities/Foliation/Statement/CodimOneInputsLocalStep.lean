import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.ThickTowers.AdaptedTowerStatements
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleStatements
import Foliation.Curves.Local.NormalModule.ChartFrameDecomposition
import Foliation.Curves.Local.BoundedCase.CasePhiLtS
import Foliation.Curves.Local.BoundedCase.DenseCaseProofs
import Foliation.Curves.Local.Uniformization.EnlargeResidueField
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne

universe u

namespace Foliation.Statement

section C1a

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

def ChartCompletionIsPowerSeries (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsBlockTower F → ∀ c : TowerChart F T, c.IsTowerChart →
    ∃ φ : c.stageRing T.numBlocks →ₐ[k] MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField,
      (∀ (i : Fin F.valueRank) (h : c.stageRing T.numBlocks), (h : Ω) = c.monomial i → φ h = MvPowerSeries.X (Sum.inl i)) ∧
      (∀ (p : T.Index) (h : c.stageRing T.numBlocks), (h : Ω) = c.normalizedCoord p → φ h = MvPowerSeries.X (Sum.inr p)) ∧
      (∀ (a : c.residueField) (h : c.stageRing T.numBlocks), (h : Ω) = (a : Ω) →
        φ h = algebraMap c.residueField (MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField) a) ∧
      ∀ n : ℕ,
        (∀ h : c.stageRing T.numBlocks, φ h ∈ (Ideal.span (Set.range
            (MvPowerSeries.X : Fin F.valueRank ⊕ T.Index → MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField))) ^ n ↔
          h ∈ (idealSpanNormLtOne (c.stageRing T.numBlocks)) ^ n) ∧
        ∀ P : MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField, ∃ h : c.stageRing T.numBlocks,
          P - φ h ∈ (Ideal.span (Set.range
            (MvPowerSeries.X : Fin F.valueRank ⊕ T.Index → MvPowerSeries (Fin F.valueRank ⊕ T.Index) c.residueField))) ^ n

end C1a

section C1b

open Curves.Local.Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def DualFormsOfFinerChart (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsBlockTower F → ∀ c0 c : TowerChart F T, c0.IsTowerChart → c.IsTowerChart →
    (∀ p, c0.normalizedCoord p ∈ c.stageRing T.numBlocks) → c0.lattice ≤ c.lattice → c0.residueField ≤ c.residueField →
    ∀ e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index,
      (∀ (i : Fin F.valueRank) (s : T.stageField F T.numBlocks), (s : Ω) = c0.monomial i →
          ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) / (s : Ω) ∈ c.stageRing T.numBlocks) ∧
      (∀ (j : Fin F.residueTrdeg) (s : T.stageField F T.numBlocks), (s : Ω) = F.residueCoord j →
          ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks) ∧
      (∀ (p : T.Index) (s : T.stageField F T.numBlocks), (s : Ω) = c0.normalizedCoord p →
          ((c.basisDerivation e s : T.stageField F T.numBlocks) : Ω) ∈ c.stageRing T.numBlocks)

def BoundedDerivationExtendsToClosure (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsBlockTower F → T.IsThick F →
  ∀ θ0 : Derivation k (T.stageField F T.numBlocks) Ω, ⊥ < derivationOrderOn (T.stageField F T.numBlocks) (fun a => θ0 a) →
  ∃ f : Ω → Ω, (∀ a : T.stageField F T.numBlocks, f a = θ0 a) ∧
    ContinuousOn f (closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω)) ∧
    (∀ a ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω),
      ∀ b ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω),
        f (a + b) = f a + f b ∧ f (a * b) = a * f b + b * f a) ∧
    (∀ (c : k), ∀ a ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω),
      f (algebraMap k Ω c * a) = algebraMap k Ω c * f a) ∧
    (∀ h ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω), h ≠ 0 →
      derivationOrderOn (T.stageField F T.numBlocks) (fun a => θ0 a) ≤ addVal (f h) - addVal h) ∧
    ((∀ a : T.stageField F T.numBlocks, θ0 a ∈ T.stageField F T.numBlocks) →
      ∀ h ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω),
        f h ∈ closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω)) ∧
    ∀ g : Ω → Ω, (∀ a : T.stageField F T.numBlocks, g a = θ0 a) →
      ContinuousOn g (closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω)) →
      Set.EqOn f g (closure ((T.stageField F T.numBlocks : IntermediateField k Ω) : Set Ω))

end C1b

section C2

universe uC2

open Curves.Local.Derivations Curves.Local.ThickTowers

variable {k Ω : Type uC2} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def AdaptedSplittingEstimates (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k Ω Ω) (A : AdaptedTowerData F D), 0 < A.tieLength →

    ((A.φ + 3 * A.τ / 4 : ℝ) : EReal) ≤ derivationOrder (lowPartTie A.splitChart A.tieLength D) ∧

    (∀ h : Ω, D h = lowPartTie A.splitChart A.tieLength D h + splitFactorTie A.splitChart A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) D * A.splitDerivation h) ∧
    splitFactorTie A.splitChart A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) D ≠ 0 ∧
    addVal (splitFactorTie A.splitChart A.tieLength (singletonBlockElem A.tower (A.tieLength - 1)) D) = ((A.φ - A.φ' : ℝ) : EReal) ∧
    (∀ a ∈ A.tower.stageField F (A.tieLength - 1), A.splitDerivation a = 0) ∧

    (∀ c ∈ residueCoordAlgClosure F, A.splitDerivation c = 0) ∧ (∀ γ ∈ divisibleValueGroup K, A.splitDerivation (F.valuePow γ) = 0) ∧
    (∀ h : Ω, h ≠ 0 → (A.φ' : EReal) + addVal h < addVal (A.splitDerivation h)) ∧

    (∀ h : Ω, h ≠ 0 → (A.φ : EReal) + addVal h < addVal (D h))

end C2

section C3

open Curves.Local.Derivations Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

structure IsStandardDenseData (S : DenseBlockData F) : Prop where
  std : IsStandardFramedSetup K F
  maxThick : S.tower.IsMaximalThick F
  tower_mem : ∀ p, S.tower.elemAt p ∈ K
  z_mem : ∀ l, S.denseBlock l ∈ K
  z_indep : AlgebraicIndependent S.baseWithTower S.denseBlock
  z_span : ∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)) a
  Rf_isChart : S.flatChart.IsTowerChart

def denseDataCoordinates (S : DenseBlockData F) : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ S.tower.Index ⊕ Fin S.trdeg → Ω
  | .inl i => F.valueCoord i
  | .inr (.inl j) => F.residueCoord j
  | .inr (.inr (.inl p)) => S.tower.elemAt p
  | .inr (.inr (.inr l)) => S.denseBlock l

def DenseCoordinatesTranscendenceBasis (S : DenseBlockData F) : Prop :=
  IsStandardDenseData S →
    AlgebraicIndependent k (denseDataCoordinates S) ∧
    (∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin k (Set.range (denseDataCoordinates S))) a) ∧
    Algebra.trdeg k K = ((F.valueRank + F.residueTrdeg + S.tower.numElems + S.trdeg : ℕ) : Cardinal)

def BasisDerivationsBounded (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ T : BlockTower Ω, T.IsMaximalThick F → ∀ c : TowerChart F T, c.IsTowerChart →
    ∀ e : Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ T.Index, ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧
      (∀ a : T.stageField F T.numBlocks, θ a = ((c.basisDerivation e a : T.stageField F T.numBlocks) : Ω)) ∧ -c.totalGap ≤ derivationOrder θ

def DenseEvaluationChainRule (S : DenseBlockData F) : Prop :=
  IsStandardDenseData S → ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → ∀ e : S.FlatCoordIndex,
    (∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = 0) ∧
    ∀ (h : Ω) (C1 C2 C3 : ℝ), C1 ∈ divisibleValueGroup K → C2 ∈ divisibleValueGroup K → C3 ∈ divisibleValueGroup K →
      0 ≤ C1 → 0 ≤ C2 → 0 ≤ C3 →
      F.valuePow C1 * h ∈ S.denseHenselAlgebra zd →
      (∃ C2' C3' : ℝ, C2' ∈ divisibleValueGroup K ∧ C3' ∈ divisibleValueGroup K ∧ 0 ≤ C2' ∧ 0 ≤ C3' ∧
        F.valuePow C2' * derivationToFun (S.basisDerivationKillingDense e) h ∈ S.denseHenselAlgebra zd ∧ ∀ l, F.valuePow C3' * S.partialDenseFn l h ∈ S.denseHenselAlgebra zd) ∧
      (F.valuePow C2 * derivationToFun (S.basisDerivationKillingDense e) h ∈ S.denseHenselAlgebra zd →
        (∀ l, F.valuePow C3 * S.partialDenseFn l h ∈ S.denseHenselAlgebra zd) →
        derivationToFun (S.basisDerivation e) (S.denseEval zd C1 h) =
          S.denseEval zd C2 (derivationToFun (S.basisDerivationKillingDense e) h) +
            ∑ l : Fin S.trdeg, derivationToFun (S.basisDerivation e) (zd.center l) * S.denseEval zd C3 (S.partialDenseFn l h))

def DerivationSplittingNormalModuleDual (S : DenseBlockData F) : Prop :=
  IsStandardDenseData S →
    ((∀ θ ∈ boundedDerivations k Ω, derivationRestrictKa K θ = 0 → θ = 0) ∧ IsCompl (boundedDerivationsRestricted K) S.relativeDerivations) ∧
    S.PartialDenseExists ∧
    (∃ b : Module.Basis (Fin S.trdeg) Ω S.relativeDerivations, ∀ q, ((b q : S.relativeDerivations) : Derivation k (algClosureInCompletion K) Ω) = S.partialDenseDerivation q) ∧
    FiniteDimensional Ω (normalSubmodule K) ∧ Module.finrank Ω (normalSubmodule K) = S.trdeg ∧
    Function.Bijective (fun ω : normalSubmodule K => S.restrictToRelative (ω : DerivationDual k (algClosureInCompletion K) Ω))

def CyclicVectorRankOne (S : DenseBlockData F) : Prop :=
  S.IsStandard → S.IsDerivationBounded → ∀ hext : ExtendsDerivation S.derivation S.extendedDerivation, ∀ h1 : S.trdeg = 1,
    let i0 : Fin S.trdeg := ⟨0, by omega⟩
    let ω : Module.Dual Ω S.relativeDerivations := S.relativeDifferentialDense i0
    let α : Fin S.trdeg → Ω := fun _ => -S.connectionEntry i0 i0
    (∀ i : Fin S.trdeg, (S.normalConnection hext)^[i] ω =
        ∑ l, (1 : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) i l • S.relativeDifferentialDense l) ∧
    (∀ q, α q ∈ completionIn K) ∧
    (S.normalConnection hext)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (S.normalConnection hext)^[q] ω ∧
    (∀ i : Fin S.trdeg, S.normalConnection hext ((S.normalConnection hext)^[i] ω) =
        matAct (companion α) (fun j : Fin S.trdeg => (S.normalConnection hext)^[j] ω) i) ∧
    newtonSlopeOfCoeffs α = addVal (S.connectionEntry i0 i0) ∧
    (newtonSlopeOfCoeffs α = ⊤ ∨ ∃ s ∈ divisibleValueGroup K, newtonSlopeOfCoeffs α = (s : EReal))

end C3

section C45

open Curves.Local.Derivations Curves.Local.BoundedCase
open Curves.Local.ThickTowers
open Curves.Local.NormalModule

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def BoundedCaseChartExists {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)}
    (U : BoundedCaseChoices K F D) : Prop :=
  ∀ Q : ℝ → RequirementRules (U.adaptedTower.tower.snoc U.denseBlock), (∀ γ, (Q γ).IsAdmissible F) → GammaOnlyAtLevelZero Q →
    ∃ c : TowerChart F (U.adaptedTower.tower.snoc U.denseBlock), c.IsTowerChart ∧ ∃ γ : ℝ, γ ∈ divisibleValueGroup K ∧ γ ∈ c.lattice ∧
      U.adaptedTower.φ ≤ γ ∧ γ < U.adaptedTower.φ + 1 ∧ (Q γ).Meets c ∧
      ∃ Dsh : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
        derivationOrderOn (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (fun h => (Dsh h : Ω)) = ((U.adaptedTower.φ : ℝ) : EReal) ∧
        (KillsBaseField F D → ∀ a : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (a : Ω) ∈ frameFieldAlgClosure F → Dsh a = 0) ∧
        ∃ V : Derivation k (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks) (U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks),
          (∀ h : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (V h : Ω) = F.valuePow (-γ) * (Dsh h : Ω)) ∧
          IsGoodLogDerivation c.restrict V ∧ derivationExtendKillingAdjoined c V ∈ c.logDerivations ∧
          (γ = U.adaptedTower.φ ∨ ∃ s : U.adaptedTower.tower.stageField F U.adaptedTower.tower.numBlocks, (s : Ω) ∈ c.restrict.stageRing U.adaptedTower.tower.numBlocks ∧ ¬ ‖(V s : Ω)‖ < 1) ∧
          ∃ (m : ℕ) (g : Fin m → (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
            (W : Fin m → Derivation k ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)
              ((U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)),
            (∀ i, W i ∈ c.logDerivations ∧ ∃ N ∈ c.lattice, (g i : Ω) = F.valuePow N ∧
              (g i : Ω) ∈ normLtOneInSubalgebra (c.stageRing (U.adaptedTower.tower.snoc U.denseBlock).numBlocks)) ∧
            (derivationExtendKillingAdjoined c V + ∑ i, g i • W i) ∈ c.logDerivations ∧
            ∀ h : (U.adaptedTower.tower.snoc U.denseBlock).stageField F (U.adaptedTower.tower.snoc U.denseBlock).numBlocks,
              ((derivationExtendKillingAdjoined c V + ∑ i, g i • W i) h : Ω) = F.valuePow (-γ) * derivationToFun D (h : Ω)

def BoundedCaseChartExistence (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)) (U : BoundedCaseChoices K F D), U.IsGoodSetup →
    U.adaptedTower.φ < U.patternStep → (U.patternStep : EReal) ≤ phiBaseField F D → BoundedCaseChartExists U

def IsCyclicVectorData {K : IntermediateField k Ω} {F : MonomialFrame K} (S : DenseBlockData F)
    (hext : ExtendsDerivation S.derivation S.extendedDerivation) (ω : Module.Dual Ω S.relativeDerivations)
    (T : Matrix (Fin S.trdeg) (Fin S.trdeg) Ω) (α : Fin S.trdeg → Ω) : Prop :=
  (∀ i l, T i l ∈ completionIn K) ∧ IsUnit T.det ∧ (∀ i l, T⁻¹ i l ∈ completionIn K) ∧
    (∀ i : Fin S.trdeg, (S.normalConnection hext)^[i] ω = ∑ l, T i l • S.relativeDifferentialDense l) ∧
    (∀ q, α q ∈ completionIn K) ∧
    (S.normalConnection hext)^[S.trdeg] ω = -∑ q : Fin S.trdeg, α q • (S.normalConnection hext)^[q] ω ∧
    (∀ i : Fin S.trdeg, S.normalConnection hext ((S.normalConnection hext)^[i] ω) =
      matAct (Curves.Local.NormalModule.companion α) (fun j : Fin S.trdeg => (S.normalConnection hext)^[j] ω) i) ∧
    (newtonSlopeOfCoeffs α = ⊤ ∨ ∃ s ∈ divisibleValueGroup K, newtonSlopeOfCoeffs α = (s : EReal))

def BoundedCaseChoicesExist (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), RestrictsToNonzeroDerivation K D → IsNormalised F D → Curves.Local.BoundedCase.IsBoundedDerivation D →
    ∀ A : AdaptedTowerData F (continuousExtension D), IsAdaptedTower A → ∀ (n : ℕ) (z : Fin n → Ω) (Rf : TowerChart F A.tower),
    0 < n → (∀ l, ‖z l‖ ≤ 1) →
    ∀ _hS : (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).IsStandard,
    ∀ hext : ExtendsDerivation (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).derivation (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).extendedDerivation,
    ∀ (ω : Module.Dual Ω (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).relativeDerivations) (T : Matrix (Fin n) (Fin n) Ω)
      (α : Fin n → Ω),
      IsCyclicVectorData (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F) hext ω T α →
    ∀ s0 ∈ divisibleValueGroup K, (s0 : EReal) ≤ newtonSlopeOfCoeffs α →
      ∃ (znew : Fin n → Ω) (C Cev : ℝ) (Sflat : Finset Ω) (ρ7 : ℝ),
        (⟨A, n, znew, Rf, C, Cev, s0, α, Sflat, ρ7⟩ : BoundedCaseChoices K F D).IsGoodSetup

def BoundedCaseGoodTowerExists (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ D : Derivation k (algClosureInCompletion K) (algClosureInCompletion K), RestrictsToNonzeroDerivation K D → KillsBaseField F D → Curves.Local.BoundedCase.IsBoundedDerivation D →
    ∀ A : AdaptedTowerData F (continuousExtension D), IsAdaptedTower A → ∀ (n : ℕ) (z : Fin n → Ω) (Rf : TowerChart F A.tower),
    0 < n → (∀ l, ‖z l‖ ≤ 1) →
    ∀ _hS : (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).IsStandard,
    ∀ hext : ExtendsDerivation (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).derivation (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).extendedDerivation,
    ∀ (ω : Module.Dual Ω (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F).relativeDerivations) (T : Matrix (Fin n) (Fin n) Ω)
      (α : Fin n → Ω),
      IsCyclicVectorData (⟨D, A.tower, n, z, Rf⟩ : DenseBlockData F) hext ω T α →
    ((A.φ : ℝ) : EReal) < newtonSlopeOfCoeffs α →
      ∃ (znew : Fin n → Ω) (C Cev s0 : ℝ) (Sflat : Finset Ω) (ρ7 : ℝ),
        A.φ < s0 ∧ (⟨A, n, znew, Rf, C, Cev, s0, α, Sflat, ρ7⟩ : BoundedCaseChoices K F D).IsGoodSetup ∧
        BoundedCaseChartExists (⟨A, n, znew, Rf, C, Cev, s0, α, Sflat, ρ7⟩ : BoundedCaseChoices K F D)

noncomputable def chartRegularParameters {K : IntermediateField k Ω} {F : MonomialFrame K} {T : BlockTower Ω} (c : TowerChart F T) :
    Fin F.valueRank ⊕ T.Index → Ω
  | .inl i => c.monomial i
  | .inr p => c.normalizedCoord p

def EnlargingResidueFieldKeepsChart (K : IntermediateField k Ω) (F : MonomialFrame K) : Prop :=
  IsStandardFramedSetup K F → ∀ (T : BlockTower Ω) (c : TowerChart F T) (kap2 : IntermediateField k Ω),
    T.IsBlockTower F → c.IsTowerChart → Curves.Local.Uniformization.IsResidueFieldEnlargement c kap2 →
    ∀ V ∈ c.logDerivations, (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ c.stageRing T.numBlocks → ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) →
      V ∈ (Curves.Local.Uniformization.chartWithResidueField c kap2).logDerivations ∧
      (∀ s : T.stageField F T.numBlocks, (s : Ω) ∈ (Curves.Local.Uniformization.chartWithResidueField c kap2).stageRing T.numBlocks →
        ‖((V s : T.stageField F T.numBlocks) : Ω)‖ < 1) ∧
      ∀ g : Fin F.valueRank ⊕ T.Index → Ω, (∀ e, g e ∈ (Curves.Local.Uniformization.chartWithResidueField c kap2).stageRing T.numBlocks) →
        (∑ e, g e * chartRegularParameters c e) ∈ idealSpanNormLtOneSq ((Curves.Local.Uniformization.chartWithResidueField c kap2).stageRing T.numBlocks) → ∀ e, ‖g e‖ < 1

end C45

section C45

def ExistsNormalProjectiveModelWithLocalRing : Prop :=
  ∀ (k K₁ K' : Type u) [Field k] [CharZero k] [Field K₁] [Field K'] [Algebra k K₁] [Algebra k K']
    [Algebra K₁ K'] [IsScalarTower k K₁ K'] [FiniteDimensional K₁ K']
    (mX : ℕ) (yX : Fin (mX + 1) → K₁), RankOne.IsProjectiveModel k yX →
    ∀ (S' : Subalgebra k K'), IsLocalRing S' → IsIntegrallyClosed S' → Algebra.EssFiniteType k S' →
      (∀ w : K', ∃ a ∈ S', ∃ b ∈ S', b ≠ 0 ∧ w = a / b) →
      (∃ R' : Subalgebra k K₁, RankOne.IsLocalRingOfModel k yX R' ∧
        RankOne.LocalRingDominates (R' : Set K₁) (S' : Set K')) →
      ∀ V : ValuationSubring K', (∀ x ∈ S', x ∈ V ∧
        (RankOne.IsNonunitIn (S' : Set K') x ↔ RankOne.IsNonunitIn (V : Set K') x)) →
      ∃ (mW : ℕ) (yW : Fin (mW + 1) → K'),
        RankOne.IsProjectiveModel k yW ∧ RankOne.IsNormalModel k yW ∧
        RankOne.ModelDominates k yW yX ∧ RankOne.IsLocalRingOfModel k yW S' ∧
        ∀ S'' : Subalgebra k K', RankOne.IsLocalRingOfModel k yW S'' →
          (∀ x ∈ S'', x ∈ V ∧
            (RankOne.IsNonunitIn (S'' : Set K') x ↔ RankOne.IsNonunitIn (V : Set K') x)) →
          S'' = S'

end C45

end Foliation.Statement
