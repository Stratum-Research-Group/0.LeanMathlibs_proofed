import Foliation.Curves.Local.Derivations.LocalDerivationStatements
import Foliation.Curves.Local.Derivations.TowerSnoc

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

structure DenseBlockData (F : MonomialFrame K) where

  derivation : Derivation k (algClosureInCompletion K) (algClosureInCompletion K)

  tower : BlockTower Ω

  trdeg : ℕ

  denseBlock : Fin trdeg → Ω

  flatChart : TowerChart F tower

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

noncomputable def derivationFn : Ω → Ω := derivationToFun S.derivation

noncomputable def baseWithTower : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range F.valueCoord ∪ Set.range F.residueCoord ∪ Set.range S.tower.elemAt)

noncomputable abbrev towerTopField : IntermediateField k Ω := S.tower.stageField F S.tower.numBlocks

abbrev towerSnocDense : BlockTower Ω := S.tower.snoc S.denseBlock

structure IsStandard : Prop where
  standard : IsStandardFramedSetup K F

  derivation_mem_field : ∀ a : algClosureInCompletion K, (a : Ω) ∈ K → ((S.derivation a : algClosureInCompletion K) : Ω) ∈ K

  exists_derivation_ne_zero : ∃ a : algClosureInCompletion K, (a : Ω) ∈ K ∧ S.derivation a ≠ 0
  tower_maxThick : S.tower.IsMaximalThick F
  tower_mem_field : ∀ p, S.tower.elemAt p ∈ K
  denseBlock_mem_field : ∀ l, S.denseBlock l ∈ K

  denseBlock_algebraicIndependent : AlgebraicIndependent S.baseWithTower S.denseBlock
  isAlgebraic_adjoin_denseBlock : ∀ a ∈ K, IsAlgebraic (IntermediateField.adjoin S.baseWithTower (Set.range S.denseBlock)) a
  flatChart_isChart : S.flatChart.IsTowerChart

abbrev FlatCoordIndex := Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ S.tower.Index

noncomputable def basisDerivation (e : S.FlatCoordIndex) : Derivation k S.towerTopField S.towerTopField := S.flatChart.basisDerivation e

noncomputable def extendedBasisDerivation (e : S.FlatCoordIndex) : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)
  then h.choose else 0

noncomputable def basisDerivationKillingDense (e : S.FlatCoordIndex) : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) := by
  classical exact
  if h : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = 0
  then h.choose else 0

noncomputable def partialDense (q : Fin S.trdeg) : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) := by
  classical exact
  if h : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = 0) ∧ ∀ l, derivationToFun θ (S.denseBlock l) = if l = q then 1 else 0
  then h.choose else 0

noncomputable def partialDenseFn (q : Fin S.trdeg) : Ω → Ω := derivationToFun (S.partialDense q)

noncomputable def coeff : S.FlatCoordIndex → Ω
  | .inl i => S.derivationFn (S.flatChart.monomial i) / S.flatChart.monomial i
  | .inr (.inl j) => S.derivationFn (F.residueCoord j)
  | .inr (.inr p) => S.derivationFn (S.flatChart.normalizedCoord p)

noncomputable def denseCoeff (l : Fin S.trdeg) : Ω := S.derivationFn (S.denseBlock l)

noncomputable def allCoeffs : S.FlatCoordIndex ⊕ Fin S.trdeg → Ω
  | .inl e => S.coeff e
  | .inr l => S.denseCoeff l

noncomputable def coeffDerivativeSet : Set Ω :=
  Set.range S.allCoeffs ∪ Set.range (fun x : (S.FlatCoordIndex ⊕ Fin S.trdeg) × Fin S.trdeg => S.partialDenseFn x.2 (S.allCoeffs x.1)) ∪
    Set.range (fun x : (S.FlatCoordIndex ⊕ Fin S.trdeg) × Fin S.trdeg × Fin S.trdeg =>
      S.partialDenseFn x.2.2 (S.partialDenseFn x.2.1 (S.allCoeffs x.1)))

def IsCoeffBound (C : ℝ) : Prop :=
  C ∈ divisibleValueGroup K ∧ 0 ≤ C ∧ ∀ h ∈ S.coeffDerivativeSet, ((-C : ℝ) : EReal) ≤ addVal h

def IsValidDenseData (zd : BlockData Ω S.trdeg) : Prop := IsBlockData K S.towerTopField S.denseBlock zd

noncomputable def denseCoordinate (zd : BlockData Ω S.trdeg) (l : Fin S.trdeg) : Ω := zd.normalizedCoord F S.denseBlock l

noncomputable def minDenseExponent (zd : BlockData Ω S.trdeg) : ℝ := by
  classical exact
  if h : 0 < S.trdeg then Finset.univ.inf' ⟨⟨0, h⟩, Finset.mem_univ _⟩ zd.radius else 0

noncomputable def denseHenselAlgebra (zd : BlockData Ω S.trdeg) : Subalgebra k Ω := blockHenselization F S.towerTopField S.denseBlock zd

noncomputable def denseEval (zd : BlockData Ω S.trdeg) (C : ℝ) (h : Ω) : Ω :=
  F.valuePow (-C) * blockEvaluation F S.towerTopField S.denseBlock zd (F.valuePow C * h)

structure IsAdmissibleChart (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop where
  isChart : c.IsTowerChart
  lastBlockData_eq : c.lastBlockData = zd

  flatChart_u_mem : ∀ p, S.flatChart.normalizedCoord p ∈ c.restrict.stageRing S.tower.numBlocks
  flatChart_lat_le : S.flatChart.lattice ≤ c.lattice
  flatChart_kap_le : S.flatChart.residueField ≤ c.residueField

  xpow_mul_centre_mem : ∀ l, F.valuePow Ca * zd.center l ∈ c.restrict.stageRing S.tower.numBlocks

  xpow_mul_coeffDerivative_mem : ∀ h ∈ S.coeffDerivativeSet, F.valuePow C * h ∈ c.stageRing S.towerSnocDense.numBlocks

  xpow_exponent_sub_min_mem : ∀ q, F.valuePow (zd.radius q - S.minDenseExponent zd) ∈ c.stageRing 0
  xpow_bound_mem : F.valuePow C ∈ c.stageRing 0
  minDenseExponent_mem_lat : S.minDenseExponent zd ∈ c.lattice

noncomputable def thickExponentDefect (c : TowerChart F S.towerSnocDense) : ℝ := ∑ p : S.tower.Index, (c.restrict.radius p - S.flatChart.radius p)

noncomputable def basisDerivationKillingDenseCoords (zd : BlockData Ω S.trdeg) (e : S.FlatCoordIndex) : Derivation k (algClosureInCompletion K) (algClosureInCompletion K) := by
  classical exact
  if h : ∃ θ : Derivation k (algClosureInCompletion K) (algClosureInCompletion K),
      (∀ a : S.towerTopField, derivationToFun θ a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧ ∀ l, derivationToFun θ (S.denseCoordinate zd l) = 0
  then h.choose else 0

noncomputable def sharpDerivationFn (zd : BlockData Ω S.trdeg) (C : ℝ) (a : Ω) : Ω :=
  ∑ e : S.FlatCoordIndex, S.denseEval zd C (S.coeff e) * derivationToFun (S.basisDerivation e) a

noncomputable def sharpDerivationDenseFn (zd : BlockData Ω S.trdeg) (C : ℝ) (a : Ω) : Ω :=
  ∑ e : S.FlatCoordIndex, S.denseEval zd C (S.coeff e) * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a

noncomputable def extendedDerivation : Derivation k Ω Ω := by
  classical exact
  if h : ∃ θ : Derivation k Ω Ω, θ ∈ boundedDerivations k Ω ∧ ∀ a : S.towerTopField, θ a = S.derivationFn a then h.choose else 0

noncomputable def derivationDefect (l : Fin S.trdeg) : Ω := S.derivationFn (S.denseBlock l) - S.extendedDerivation (S.denseBlock l)

noncomputable def derivationOfDenseDifference (zd : BlockData Ω S.trdeg) (l : Fin S.trdeg) : Ω :=
  S.denseCoeff l - ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivation e) (zd.center l)

noncomputable def logDerivativeOfMonomial (zd : BlockData Ω S.trdeg) (l : Fin S.trdeg) : Ω :=
  S.derivationFn (F.valuePow (zd.radius l)) / F.valuePow (zd.radius l)

noncomputable def approxConnectionEntry (zd : BlockData Ω S.trdeg) (i q : Fin S.trdeg) : Ω :=
  S.partialDenseFn q (S.denseCoeff i) - ∑ e : S.FlatCoordIndex, derivationToFun (S.basisDerivation e) (zd.center i) * S.partialDenseFn q (S.coeff e)

noncomputable def connectionEntry (l q : Fin S.trdeg) : Ω :=
  S.partialDenseFn q (S.denseCoeff l) - ∑ e : S.FlatCoordIndex, S.extendedBasisDerivation e (S.denseBlock l) * S.partialDenseFn q (S.coeff e)

noncomputable def normalizedEvalDerivative (zd : BlockData Ω S.trdeg) (C : ℝ) (i : Fin S.trdeg) : Ω :=
  F.valuePow (-zd.radius i) * S.denseEval zd C (S.derivationOfDenseDifference zd i)

noncomputable def normalizedEvalConnection (zd : BlockData Ω S.trdeg) (C s0 : ℝ) (i q : Fin S.trdeg) : Ω :=
  F.valuePow (((q : ℝ) - i - 1) * s0) * S.denseEval zd C (S.approxConnectionEntry zd i q)

noncomputable def thresholdExponent (M s0 C σ : ℝ) : ℝ := M - 2 * S.trdeg * |s0| - 2 * C - σ

end DenseBlockData
end Foliation.Curves.Local.NormalModule
