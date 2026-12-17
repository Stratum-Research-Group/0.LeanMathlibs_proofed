import Foliation.Curves.Local.NormalModule.TopFieldAndLowerRequirements

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

namespace DenseBlockData

variable {F : MonomialFrame K} (S : DenseBlockData F)

def IsInfiniteBreadthBlock : Prop :=
  IsBreadthBlock K S.towerTopField S.denseBlock ∧ (∀ l, breadth S.towerTopField (S.denseBlock l) = ⊤) ∧ S.denseTopField = algClosureInCompletion K

def AdmissibleChartFrames (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  S.IsCoeffBound C → (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →

  (0 ≤ S.thickExponentDefect c ∧ ((S.thickExponentDefect c : ℝ) : EReal) ≤ S.flatChart.totalGap ∧
    (∀ e : S.FlatCoordIndex, ∃ s : S.towerTopField, (s : Ω) = F.valuePow (S.thickExponentDefect c) ∧ s • S.basisDerivation e ∈ c.restrict.logDerivations) ∧
    ∀ (e : S.FlatCoordIndex) (l : Fin S.trdeg),
      F.valuePow (S.thickExponentDefect c + Ca) * derivationToFun (S.basisDerivation e) (zd.center l) ∈ c.restrict.stageRing S.tower.numBlocks) ∧

  (∀ e : S.FlatCoordIndex, (∀ a : S.towerTopField, derivationToFun (S.basisDerivationKillingDenseCoords zd e) a = ((S.basisDerivation e a : S.towerTopField) : Ω)) ∧
    (∀ l, derivationToFun (S.basisDerivationKillingDenseCoords zd e) (S.denseCoordinate zd l) = 0) ∧
    ∃ θ ∈ c.logDerivations, ∀ a : S.denseTopField,
      ((θ a : S.denseTopField) : Ω) = F.valuePow (S.thickExponentDefect c) * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a) ∧

  ∀ q : Fin S.trdeg, (∀ a : S.towerTopField, S.partialDenseFn q a = 0) ∧ (∀ l, S.partialDenseFn q (S.denseBlock l) = if l = q then 1 else 0) ∧
    ∀ a : S.denseTopField, ((S.partialDenseCoordinate c q a : S.denseTopField) : Ω) = F.valuePow (zd.radius q) * S.partialDenseFn q a

def DerivationDecomposition (C : ℝ) (zd : BlockData Ω S.trdeg) : Prop :=
  S.IsCoeffBound C → S.IsValidDenseData zd →
  (∀ a : algClosureInCompletion K, S.derivationFn a = ∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a +
      ∑ l : Fin S.trdeg, S.derivationFn (S.denseCoordinate zd l) * (F.valuePow (zd.radius l) * S.partialDenseFn l a)) ∧
  (∀ l, S.derivationFn (S.denseCoordinate zd l) = F.valuePow (-zd.radius l) * S.derivationOfDenseDifference zd l - S.logDerivativeOfMonomial zd l * S.denseCoordinate zd l) ∧
  (∀ l (cq : Fin F.valueRank → ℚ), zd.radius l = ∑ i, (cq i : ℝ) * addValReal (F.valueCoord i) →
    S.logDerivativeOfMonomial zd l = ∑ i, (cq i : Ω) * S.frameLogDerivative i) ∧
  (∀ l, ∃ w : Fin F.valueRank → ℚ, S.logDerivativeOfMonomial zd l = ∑ i, (w i : Ω) * S.coeff (.inl i)) ∧
  (∀ l, S.baseDerivationOrder ≤ addVal (S.logDerivativeOfMonomial zd l)) ∧ (∀ l, ((-C : ℝ) : EReal) ≤ addVal (S.logDerivativeOfMonomial zd l)) ∧
  ((∀ a ∈ frameFieldAlgClosure F, S.derivationFn a = 0) → ∀ l, S.logDerivativeOfMonomial zd l = 0)

def CoeffEvApproximation (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  S.IsCoeffBound C → S.IsAdmissibleChart C Ca zd c →
  ∀ e : S.FlatCoordIndex, S.InXPowMulChart c (S.minDenseExponent zd - C) (S.coeff e - S.denseEval zd C (S.coeff e)) ∧
    ((S.minDenseExponent zd - C : ℝ) : EReal) ≤ addVal (S.coeff e - S.denseEval zd C (S.coeff e))

def DhatGrowthBounds (C : ℝ) (zd : BlockData Ω S.trdeg) : Prop :=
  S.IsCoeffBound C →
  (((-C : ℝ) : EReal) - S.flatChart.totalGap ≤ derivationOrder S.extendedDerivation) ∧
  ((∃ (Ca : ℝ) (c : TowerChart F S.towerSnocDense), (Ca = 0 ∨ Ca = C) ∧ S.IsAdmissibleChart C Ca zd c) →
    ((S.minDenseExponent zd - C : ℝ) : EReal) - S.flatChart.totalGap ≤
      derivationOrderOn S.towerTopField (fun a => S.extendedDerivation a - S.sharpDerivationFn zd C a)) ∧
  ∀ (Ca : ℝ) (c : TowerChart F S.towerSnocDense), (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
    ∃ θ ∈ c.logDerivations, ∀ a : S.denseTopField, ((θ a : S.denseTopField) : Ω) =
      F.valuePow (-(S.minDenseExponent zd - C - S.thickExponentDefect c)) *
        (∑ e : S.FlatCoordIndex, S.coeff e * derivationToFun (S.basisDerivationKillingDenseCoords zd e) a - S.sharpDerivationDenseFn zd C a)

def ApproxConnectionMatrixBounds (C Ca : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  S.IsCoeffBound C → (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
  (∀ i q, S.partialDenseFn q (S.derivationOfDenseDifference zd i) = S.approxConnectionEntry zd i q) ∧
  (∀ i q, ((S.minDenseExponent zd : ℝ) : EReal) - S.flatChart.totalGap - ((C : ℝ) : EReal) ≤ addVal (S.approxConnectionEntry zd i q - S.connectionEntry i q)) ∧
  (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
  ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
    ∀ i q, S.InXPowMulChart c (S.minDenseExponent zd - 2 * C - S.thickExponentDefect c) (S.approxConnectionEntry zd i q - S.denseEval zd Cev (S.approxConnectionEntry zd i q))

def ZetaDerivativeLinearForm (C M s0 : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  S.IsCoeffBound C → M ∈ divisibleValueGroup K → s0 ∈ divisibleValueGroup K → (∀ i : Fin S.trdeg, zd.radius i = M + (i : ℕ) * s0) →
  ∀ Ca : ℝ, (Ca = 0 ∨ Ca = C) → S.IsAdmissibleChart C Ca zd c →
  F.valuePow |s0| ∈ c.stageRing 0 → S.thresholdExponent M s0 C (S.thickExponentDefect c) ∈ c.lattice →
  (((M - 3 * C - 2 * S.trdeg * |s0| : ℝ) : EReal) - S.flatChart.totalGap ≤ ((S.thresholdExponent M s0 C (S.thickExponentDefect c) : ℝ) : EReal)) ∧
  (∀ i, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.derivationOfDenseDifference zd i)) ∧
  (∀ i q, S.InXPowMulChart c (-(2 * C + S.thickExponentDefect c)) (S.approxConnectionEntry zd i q)) ∧
  ∀ Cev : ℝ, Cev ∈ c.lattice → 0 ≤ Cev → (∀ i, F.valuePow Cev * S.derivationOfDenseDifference zd i ∈ c.stageRing S.towerSnocDense.numBlocks) →
    (∀ i q, F.valuePow Cev * S.approxConnectionEntry zd i q ∈ c.stageRing S.towerSnocDense.numBlocks) →
    (∀ i, S.normalizedEvalDerivative zd Cev i ∈ S.towerTopField ∧ ∀ q, S.normalizedEvalConnection zd Cev s0 i q ∈ S.towerTopField) ∧
    ∀ i, S.InXPowMulChart c (S.thresholdExponent M s0 C (S.thickExponentDefect c))
      (S.derivationFn (S.denseCoordinate zd i) - (S.normalizedEvalDerivative zd Cev i + F.valuePow s0 * ∑ q, S.normalizedEvalConnection zd Cev s0 i q * S.denseCoordinate zd q -
        S.logDerivativeOfMonomial zd i * S.denseCoordinate zd i))

def UnboundedChartRequirement (C M e Cev : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  e - M ∈ c.lattice ∧ F.valuePow (M - e - C - S.thickExponentDefect c) ∈ normLtOneInSubalgebra (c.stageRing 0) ∧
  ∀ l : Fin S.trdeg, S.denseEval zd Cev (S.derivationOfDenseDifference zd l) = 0 ∨
    (c.restrict.IsMonomialTimesUnit S.tower.numBlocks (addValReal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l))) (S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) ∧
      F.valuePow (addValReal (S.denseEval zd Cev (S.derivationOfDenseDifference zd l)) - e) ∈ c.stageRing 0)

def RescaledDerivationGoodWithUnit (M e : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense) : Prop :=
  ∃ θ ∈ c.logDerivations, (∀ a : S.denseTopField, ((θ a : S.denseTopField) : Ω) = F.valuePow (M - e) * S.derivationFn a) ∧ c.IsGoodDerivation θ ∧
    ∃ l : Fin S.trdeg, F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l) ∈ c.stageRing S.towerSnocDense.numBlocks ∧
      F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l) ≠ 0 ∧ (F.valuePow (M - e) * S.derivationFn (S.denseCoordinate zd l))⁻¹ ∈ c.stageRing S.towerSnocDense.numBlocks

def UnboundedCaseGoodChartExists (C : ℝ) : Prop :=
  S.IsCoeffBound C → 0 < S.trdeg → derivationOrderOn (algClosureInCompletion K) (fun a => S.derivationFn a) = ⊥ →
  (∃ l, S.derivationDefect l ≠ 0) ∧ ∃ e : ℝ, e ∈ divisibleValueGroup K ∧ (e : EReal) = ⨅ l, addVal (S.derivationDefect l) ∧
  (∀ (M : ℝ) (zd : BlockData Ω S.trdeg) (c : TowerChart F S.towerSnocDense), M ∈ divisibleValueGroup K →
      ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal) → (∀ l, zd.radius l = M) →
      S.IsAdmissibleChart C 0 zd c →
      (∃ Cev : ℝ, Cev ∈ divisibleValueGroup K ∧ 0 ≤ Cev ∧ (∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) ∧
        S.UnboundedChartRequirement C M e Cev zd c) →
      S.RescaledDerivationGoodWithUnit M e zd c) ∧
  ((∀ l, ‖S.denseBlock l‖ ≤ 1) →
    ∀ Top : Finset Ω, (↑Top : Set Ω) ⊆ normLeOneIn (algClosureInCompletion K) → ∃ rho0 : ℝ, 0 ≤ rho0 ∧
      ∀ M : ℝ, M ∈ divisibleValueGroup K → rho0 < M → ((|e| + C + 1 : ℝ) : EReal) + S.flatChart.totalGap < (M : EReal) →
      ∀ zd : BlockData Ω S.trdeg, S.IsValidDenseData zd → (∀ l, zd.radius l = M) →
      ∀ Q : S.LowerLevelRequirements, Q.IsValid →
        ∃ c : TowerChart F S.towerSnocDense, S.IsAdmissibleChart C 0 zd c ∧ Q.IsMetBy c.restrict ∧ (↑Top : Set Ω) ⊆ c.stageRing S.towerSnocDense.numBlocks ∧
          (∀ Cev : ℝ, Cev ∈ divisibleValueGroup K → 0 ≤ Cev → (∀ l, F.valuePow Cev * S.derivationOfDenseDifference zd l ∈ S.denseHenselAlgebra zd) →
            S.UnboundedChartRequirement C M e Cev zd c) ∧
          S.RescaledDerivationGoodWithUnit M e zd c)

end DenseBlockData

end Foliation.Curves.Local.NormalModule
