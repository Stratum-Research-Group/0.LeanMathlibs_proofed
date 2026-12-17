import Foliation.Curves.LocalToGlobal.StrictHenselianSetting
import Foliation.Statement.LocalUniformizationAfterFiniteGaloisExtensionRankOne
import Foliation.Statement.LogCanonicalModification

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable (S : StrictHenselianSetting k Ω E)

def coefficientFieldAndParams : Set E := S.liftFieldAlgClosure ∪ Set.range S.regularParams

noncomputable def valuationRingLiftAdjoinScaledParams (M : Fin S.dim → ℝ) : Subalgebra k E := Algebra.adjoin k (S.valuationRingLift ∪ Set.range (S.scaledParam M))

def scaledParamIdealSet (H : Subalgebra k E) (M : Fin S.dim → ℝ) : Set E := {z | ∃ a : H, (a : E) = z ∧ a ∈ S.scaledParamIdeal H M}

noncomputable def normalizedDerivationPrincipalPart (Ch : ExpansionChoices S) (s0 M : ℝ) : Derivation k E E :=
  (∑ p : S.CoordIndex, S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) • S.coordDerivationScaled (S.scaleExponent s0 M) p) +
  (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then
      ((S.residueEvalInv (S.derivParamLogResidue i) - S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M i))) * S.scaledParam (S.scaleExponent s0 M) i) • S.scaledParamDerivation (S.scaleExponent s0 M) i
    else 0) +
  ∑ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then
      (S.liftedMonomial (-(S.scaleExponent s0 M l)) * S.residueEvalInv (S.derivParamResidue l) +
        (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then
          S.liftedMonomial (S.scaleExponent s0 M l' - S.scaleExponent s0 M l) * Ch.derivParamExpansionBlock l l' * S.scaledParam (S.scaleExponent s0 M) l' else 0) -
        S.residueEvalInv (S.monomialLogDerivative (S.scaleExponent s0 M l)) * S.scaledParam (S.scaleExponent s0 M) l) • S.scaledParamDerivation (S.scaleExponent s0 M) l
    else 0

def ChartMeetsDynamicRequirements (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) : Prop :=
  ∀ p : S.extendedTower.Index, (∀ p' : S.CoordIndex, S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ c.stageRing p.1.val) ∧
    S.frame.valuePow (Cq (c.center p)) ∈ c.stageRing 0

noncomputable def principalPartChartExponents (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M : ℝ) : Set ℝ :=
  {Ch.scaleConstant, S.centreBound Cq c.dataPairs, |s0|, M} ∪
    {N | ∃ p : S.extendedTower.Index, N = Cq (c.center p) ∨ N = S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)} ∪
    {N | ∃ i : Fin S.dim, N = S.scaleExponent s0 M i - Ch.minScale}

def ActsAsDualCoordinate (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ)
    (θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E)
    (e e' : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim) : Prop :=
  let co : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E := fun
    | .inl (.inl i) => S.chartMonomialCoord c i
    | .inl (.inr (.inl j)) => S.residueEvalInv (S.frame.residueCoord j)
    | .inl (.inr (.inr p)) => S.residueEvalInv (c.normalizedCoord p)
    | .inr i => S.scaledParam M i
  let isBd : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Prop := fun
    | .inl (.inl _) => True
    | .inr i => (i : ℕ) < S.numRoots
    | _ => False
  (e = e' → ((isBd e → θ e (co e) = co e) ∧ (¬ isBd e → θ e (co e) = 1))) ∧ (e ≠ e' → θ e (co e') = 0)

noncomputable def rootsAtCenter (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Fin S.frame.valueRank ⊕ Fin S.numRoots → E
  | .inl i => S.chartMonomialCoord c i
  | .inr i => if h : (i : ℕ) < S.dim then S.scaledParam M ⟨i, h⟩ else 0

def HasGoodParametersAtCenter (Ch : ExpansionChoices S) (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Prop :=
  let Kp : IntermediateField S.functionField E :=
    IntermediateField.adjoin S.functionField (Set.range (S.rootsAtCenter c M) ∪ {ζ | ζ ^ S.kummerDegree c = 1})
  let Sp : Subalgebra k E := S.chartInterKummer c M ⊓ (Kp.restrictScalars k).toSubalgebra
  (∃ u : E, u ≠ 0 ∧ u ∈ Sp ∧ u⁻¹ ∈ Sp ∧ ∃ b : Fin S.frame.valueRank → ℕ, (∀ i, 0 < b i) ∧
    Ch.boundaryEquation = u * (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam M i ^ Ch.boundaryExponent i) ∧
  IsRegularLocalRing Sp ∧
  (∀ i, S.rootsAtCenter c M i ∈ Sp ∧ Statement.CompleteModels.IsNonunitIn (Sp : Set E) (S.rootsAtCenter c M i)) ∧
  (∀ cf : Fin S.frame.valueRank ⊕ Fin S.numRoots → E, (∀ i, cf i ∈ Sp) →
    (∑ i, cf i * S.rootsAtCenter c M i) ∈ ((↑) : Sp → E) '' ((Statement.CompleteModels.maximalIdealOf k Sp ^ 2 : Ideal Sp) : Set Sp) →
    ∀ i, Statement.CompleteModels.IsNonunitIn (Sp : Set E) (cf i)) ∧
  ∃ c0 : Fin S.frame.valueRank ⊕ Fin S.numRoots → ℤ,
    (∀ s ∈ Sp, (∏ i, S.rootsAtCenter c M i ^ c0 i)⁻¹ * S.foliationDerivation s ∈ Sp) ∧
    (∀ i, ∃ g ∈ Sp, (∏ j, S.rootsAtCenter c M j ^ c0 j)⁻¹ * S.foliationDerivation (S.rootsAtCenter c M i) = S.rootsAtCenter c M i * g) ∧
    Statement.CompleteModels.IsLogCanonicalAt k Sp (fun x => (∏ i, S.rootsAtCenter c M i ^ c0 i)⁻¹ * S.foliationDerivation x)

end StrictHenselianSetting

def CoefficientFieldLifts (S : StrictHenselianSetting k Ω E) : Prop :=
  (S.liftField : Set E) ⊆ S.localRing ∧
  (∀ a ∈ S.liftField, ∀ b ∈ S.liftField, S.residueMap a = S.residueMap b → a = b) ∧
  (∀ a ∈ S.residueField, IsAlgebraic (IntermediateField.adjoin k (S.residueMap '' (S.liftField : Set E))) a) ∧
  (∃ L : IntermediateField k E, (L : Set E) = S.liftFieldAlgClosure) ∧
  (∀ a ∈ S.liftFieldAlgClosure, ∀ b ∈ S.liftFieldAlgClosure, S.residueEval a = S.residueEval b → a = b) ∧ (∀ a ∈ algClosureInCompletion S.residueField, ∃ h ∈ S.liftFieldAlgClosure, S.residueEval h = a) ∧
  AlgebraicIndependent S.liftField S.regularParams ∧
  IsHenselizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.strictHenselization S.residueEvalKernel

def ValuationRingPreimageHenselian (S : StrictHenselianSetting k Ω E) : Prop :=
  ((S.valuationRingPreimage : Set E) = {h | h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1} ∧ IsHenselianLocalAt S.valuationRingPreimage S.positiveValuationSet) ∧
  (∀ a ∈ S.valuationRingPreimage, ∀ b ∈ S.valuationRingPreimage, S.residueValuation (a * b) = S.residueValuation a + S.residueValuation b ∧ min (S.residueValuation a) (S.residueValuation b) ≤ S.residueValuation (a + b)) ∧
  S.residueValuation 1 = 0 ∧ S.residueValuation 0 = ⊤ ∧ (∀ a ∈ S.valuationRingPreimage, 0 ≤ S.residueValuation a) ∧ (∀ a ∈ S.valuationRingPreimage, a ∈ S.positiveValuationSet → 0 < S.residueValuation a) ∧
  ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField) →
    ((∀ s ∈ S.valuationRingLiftAdjoinScaledParams M, s ∈ S.valuationRingPreimage) ∧
      ∀ s : S.valuationRingLiftAdjoinScaledParams M, (s : E) ∈ S.positiveValuationSet ↔
        s ∈ Ideal.span {a : S.valuationRingLiftAdjoinScaledParams M | ((a : E) ∈ S.valuationRingLift ∧ (a : E) ∈ S.positiveValuationSet) ∨ ∃ i, (a : E) = S.scaledParam M i}) ∧
    (S.valuationRingScaledHenselization M ≤ S.valuationRingPreimage ∧ IsHenselizationAt (S.valuationRingLiftAdjoinScaledParams M) (S.valuationRingScaledHenselization M) S.positiveValuationSet) ∧
    ((S.scaledParamIdeal (S.valuationRingScaledHenselization M) M).IsPrime ∧ (∀ h : S.valuationRingScaledHenselization M, h ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M ↔ S.residueEval h = 0) ∧
      (∀ h ∈ S.valuationRingScaledHenselization M, S.residueEval h ∈ normLeOneIn (algClosureInCompletion S.residueField)) ∧ (∀ a ∈ normLeOneIn (algClosureInCompletion S.residueField), ∃ h ∈ S.valuationRingScaledHenselization M, S.residueEval h = a) ∧
      ∃ hle : localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel ≤ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel,
        @Algebra.LocalIndEtale (localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel) (localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra ∧
        ∀ h ∈ localizationAt (S.valuationRingScaledHenselization M) S.residueEvalKernel, ∃ c ∈ localizationAt (Algebra.adjoin k S.coefficientFieldAndParams) S.residueEvalKernel, S.residueEval (h - c) = 0)

def MemScaledHenselizationForLargeExponents (S : StrictHenselianSetting k Ω E) : Prop :=
  ∀ h ∈ S.strictHenselization, 0 ≤ S.residueValuation h → ∃ M0 ∈ divisibleValueGroup S.residueField, 0 ≤ M0 ∧ ∀ M : Fin S.dim → ℝ,
    (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M0 ≤ M i) →
    ∃ hA : h ∈ S.valuationRingScaledHenselization M, (S.residueEval h = 0 → (⟨h, hA⟩ : S.valuationRingScaledHenselization M) ∈ S.scaledParamIdeal (S.valuationRingScaledHenselization M) M) ∧
      (0 < S.residueValuation h → (⟨h, hA⟩ : S.valuationRingScaledHenselization M) ∈ S.positiveValuationIdeal (S.valuationRingScaledHenselization M))

def ScaledHenselizationPassesDown (S : StrictHenselianSetting k Ω E) : Prop :=
  (∀ M0 : ℝ, M0 ∈ divisibleValueGroup S.residueField → ∀ h ∈ S.valuationRingScaledHenselization (S.constExponent M0), ∃ S0 : Finset Ω, (S0 : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧
    ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq → (S0 : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent M0)) ∧
  ∀ (M0 : ℝ) (M : Fin S.dim → ℝ), M0 ∈ divisibleValueGroup S.residueField → (∀ i, M i ∈ divisibleValueGroup S.residueField) →
    ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq → (∀ i, S.frame.valuePow (M i - M0) ∈ Bq) →
      S.subringScaledHenselization Bq (S.constExponent M0) ≤ S.subringScaledHenselization Bq M

def TowerDerivationsBoundedOnCharts (S : StrictHenselianSetting k Ω E) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq →
    (∀ (p : S.extendedTower.Index) (a : Ω), a ∈ S.extendedTower.stageField S.frame p.1.val → ∀ p' : S.CoordIndex,
      S.frame.valuePow (Cq a) * derivationToFun (S.coordDerivation p') a ∈ normLeOneIn (S.extendedTower.stageField S.frame p.1.val)) ∧
    ∀ c : TowerChart S.frame S.extendedTower, c.IsTowerChart →
      S.centreBound Cq c.dataPairs ∈ divisibleValueGroup S.residueField ∧ 0 ≤ S.centreBound Cq c.dataPairs ∧
      (S.ChartMeetsDynamicRequirements Cq c → S.frame.valuePow (S.centreBound Cq c.dataPairs) ∈ c.stageRing 0 →
        (∀ p : S.extendedTower.Index, S.frame.valuePow (S.centreBound Cq c.dataPairs - c.radius p - Cq (c.center p)) ∈ c.stageRing 0) →
        ∀ p : S.CoordIndex, ∃ θ ∈ c.logDerivations, ∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks,
          (θ h : Ω) = S.frame.valuePow (S.centreBound Cq c.dataPairs) * derivationToFun (S.coordDerivation p) (h : Ω))

def PrincipalPartApproximation (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M : ℝ), s0 ∈ divisibleValueGroup S.residueField → M ∈ divisibleValueGroup S.residueField →
    (S.ExistsNonzeroParamResidue → s0 = 0) → Ch.minScale ≤ M - S.dim * |s0| →
    c.IsTowerChart → (Ch.requiredConstants : Set Ω) ⊆ c.stageRing S.extendedTower.numBlocks → S.ChartMeetsDynamicRequirements Cq c →
    (Ch.scaleConstant ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧ Ch.minScale ∈ c.lattice ∧ M ∈ c.lattice ∧ s0 ∈ c.lattice) →
    (∀ N ∈ S.principalPartChartExponents Ch Cq c s0 M, S.frame.valuePow N ∈ c.stageRing 0) →
    MemMonomialMulLogDerivations (S.chartScaledHenselization c (S.scaleExponent s0 M)) (S.chartBoundary c (S.scaleExponent s0 M)) (S.liftedMonomial (M - S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0))
      (S.normalizedDerivation - S.normalizedDerivationPrincipalPart Ch s0 M)

def ScaledDerivationIsGood (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) →
    S.goodnessExponent s0 M ∈ divisibleValueGroup S.residueField ∧ S.goodnessExponent s0 M ∈ c.lattice ∧
    S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) (S.liftedMonomial (-(S.goodnessExponent s0 M)) • S.normalizedDerivation) ∧
    S.IsGoodChartLogDerivation c (S.scaleExponent s0 M) ((S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M))⁻¹ • S.foliationDerivation) ∧
    ∃ (b : Fin S.frame.valueRank → ℤ) (cc : Fin S.dim → ℤ), (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → cc i = 0) ∧
      S.normalizingMonomial * S.liftedMonomial (S.goodnessExponent s0 M) = (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ cc i

def ChartRingContainsAffineRing (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT →
    S.affineRing ≤ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧
    (∀ s ∈ S.strictHenselization, S.residueEval s ≠ 0 → s / S.residueEvalInv (S.residueEval s) ∈ Ch.requiredList → c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal (S.residueEval s)) (S.residueEval s) →
      s / S.residueEvalInv (S.residueEval s) - 1 ∈ S.scaledParamIdealSet (S.chartScaledHenselization c (S.scaleExponent s0 M)) (S.scaleExponent s0 M) ∧
      StrictHenselianSetting.IsUnitMulLaurentMonomial (S.chartScaledHenselization c (S.scaleExponent s0 M)) (S.chartMonomialCoord c) s) ∧
    ((∀ j, Ch.idealGenerators j / S.liftedMonomial 1 ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧
      (∃ a : Fin Ch.numIdealGenerators → E, (∀ j, a j ∈ S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧ S.liftedMonomial 1 = ∑ j, a j * Ch.idealGenerators j) ∧
      ∀ i, S.frame.valuePow (1 - c.exponent i) ∈ c.stageRing 0) ∧
    ∃ v ∈ S.chartScaledHenselization c (S.scaleExponent s0 M), v ≠ 0 ∧ v⁻¹ ∈ S.chartScaledHenselization c (S.scaleExponent s0 M) ∧ ∃ b : Fin S.frame.valueRank → ℤ, (∀ i, 0 < b i) ∧
      Ch.boundaryEquation = v * (∏ i, S.chartMonomialCoord c i ^ b i) * ∏ i, S.scaledParam (S.scaleExponent s0 M) i ^ Ch.boundaryExponent i

def GaloisClosureChartEtale (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →
    (FiniteDimensional S.functionField (S.kummerExtension c) ∧ IsGalois S.functionField (S.kummerExtension c) ∧
      (S.kummerExtension c : Set E) ⊆ StrictHenselianSetting.fractionSet (S.chartScaledHenselization c (S.scaleExponent s0 M))) ∧
    ((S.chartInterKummer c (S.scaleExponent s0 M) : Set E) =
        localizationAt (Algebra.adjoin k {h | h ∈ S.kummerExtension c ∧ IsIntegral (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) h}) S.positiveValuationSet ∧
      (∃ hle : S.chartPolynomialLocalization c (S.scaleExponent s0 M) ≤ S.chartInterKummer c (S.scaleExponent s0 M),
        @Algebra.EssentiallyEtale (S.chartPolynomialLocalization c (S.scaleExponent s0 M)) (S.chartInterKummer c (S.scaleExponent s0 M)) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra) ∧
      (∃ _ : IsRegularLocalRing (S.chartInterKummer c (S.scaleExponent s0 M)),
        Ideal.span {a : S.chartInterKummer c (S.scaleExponent s0 M) | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
          ∃ i, (a : E) = S.scaledParam (S.scaleExponent s0 M) i} = IsLocalRing.maximalIdeal (S.chartInterKummer c (S.scaleExponent s0 M)) ∧
        ringKrullDim (S.chartInterKummer c (S.scaleExponent s0 M)) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧
      Ideal.span {a : S.chartScaledHenselization c (S.scaleExponent s0 M) | (a : E) ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ (a : E) ∈ S.positiveValuationSet} =
        S.positiveValuationIdeal (S.chartScaledHenselization c (S.scaleExponent s0 M)) ∧
      ∃ hle : S.chartInterKummer c (S.scaleExponent s0 M) ≤ S.chartScaledHenselization c (S.scaleExponent s0 M),
        @Module.FaithfullyFlat (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartScaledHenselization c (S.scaleExponent s0 M)) _ _
          (Subalgebra.inclusion hle).toRingHom.toAlgebra.toModule) ∧
    ∀ σ : E ≃ₐ[S.functionField] E,
      (∀ j, σ (S.residueEvalInv (S.frame.residueCoord j)) = S.residueEvalInv (S.frame.residueCoord j)) ∧
      (∀ i, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧ σ (S.chartMonomialCoord c i) = ζ * S.chartMonomialCoord c i) ∧
      (∀ i, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧
        σ (S.scaledParam (S.scaleExponent s0 M) i) = ζ * S.scaledParam (S.scaleExponent s0 M) i) ∧
      ∀ p : S.extendedTower.Index, ∃ ζ : E, (∃ N : ℕ, 0 < N ∧ ζ ^ N = 1) ∧
        σ (S.residueEvalInv (c.normalizedCoord p)) = ζ⁻¹ * (S.residueEvalInv (c.normalizedCoord p) + S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p)))) ∧
        (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) = 0 ∨
          StrictHenselianSetting.IsUnitMulLaurentMonomial (S.chartInterKummer c (S.scaleExponent s0 M)) (S.chartMonomialCoord c)
            (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))))) ∧
        (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))) ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∨
          (S.liftedMonomial (-(c.radius p)) * (S.residueEvalInv (c.center p) - σ (S.residueEvalInv (c.center p))))⁻¹ ∈ S.chartInterKummer c (S.scaleExponent s0 M))

def ChartScaledHenselizationIsRegular (S : StrictHenselianSetting k Ω E) : Prop :=
  ∀ (c : TowerChart S.frame S.extendedTower), c.IsTowerChart → ∀ M : Fin S.dim → ℝ, (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ M i ∈ c.lattice) →
    S.chartScaledHenselization c M ≤ S.valuationRingScaledHenselization M ∧
    IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet ∧
    (∃ _ : IsRegularLocalRing (S.chartScaledHenselization c M),
      Ideal.span {a : S.chartScaledHenselization c M | (∃ i, (a : E) = S.chartMonomialCoord c i) ∨ (∃ p, (a : E) = S.residueEvalInv (c.normalizedCoord p)) ∨
        ∃ i, (a : E) = S.scaledParam M i} = IsLocalRing.maximalIdeal (S.chartScaledHenselization c M) ∧
      ringKrullDim (S.chartScaledHenselization c M) = ((S.frame.valueRank + Fintype.card S.extendedTower.Index + S.dim : ℕ) : WithBot ℕ∞)) ∧
    ∃ θ : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → Derivation k E E,
      (∀ e, θ e ∈ S.chartLogDerivations c M) ∧
      (∀ e e', S.ActsAsDualCoordinate c M θ e e') ∧
      ∀ V ∈ S.chartLogDerivations c M, ∃ g : (Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index) ⊕ Fin S.dim → E,
        (∀ e, g e ∈ S.chartScaledHenselization c M) ∧ V = ∑ e, g e • θ e

def ResidueDerivationExtension (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  S.NoNonzeroParamResidue → (∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = derivationToFun S.residueDerivation (S.residueEval h)) ∧
    ∀ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.numRoots ≤ (l' : ℕ) → S.residueEval (Ch.derivParamExpansionBlock l l') = S.connectionMatrix l l'

def IsMonomialGenerated (H : Subalgebra k E) {r : ℕ} (x : Fin r → E) (s : E) : Prop :=
  ∃ b : Fin r → ℕ, s / ∏ i, x i ^ b i ∈ H ∧ (∏ i, x i ^ b i) / s ∈ H

def integralOverCoordLocalization (St : Subalgebra k E) {K : IntermediateField k E} (Kt : IntermediateField K E)
    (Co : Finset E) : Set E :=
  {x | x ∈ Kt ∧ ∃ p : Polynomial E, p.Monic ∧
    (∀ j, p.coeff j ∈ {z | ∃ a ∈ Algebra.adjoin k (Co : Set E), ∃ b ∈ Algebra.adjoin k (Co : Set E), b ≠ 0 ∧
      ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b ∧ z = a / b}) ∧ p.eval x = 0}

def GaloisChartHypotheses (A : Subalgebra k E) (wv : E → ℝ) {nb : ℕ} (beta : Fin nb → E) {K : IntermediateField k E}
    (Kt : IntermediateField K E) (St : Subalgebra k E) (Co : Finset E) {r : ℕ} (xp : Fin r → E)
    (α s : E → E) : Prop :=
  FiniteDimensional K Kt ∧ IsGalois K Kt ∧ IsLocalRing St ∧ (St : Set E) ⊆ Kt ∧
  (∀ x ∈ Kt, ∃ a ∈ St, ∃ b ∈ St, b ≠ 0 ∧ x = a / b) ∧ (∀ c ∈ Co, c ∈ St) ∧ (∀ i, xp i ∈ Co) ∧

  IsIntegrallyClosed St ∧ {x | x ∈ Kt ∧ IsIntegral A x} ⊆ (St : Set E) ∧

  (St : Set E) = {z | ∃ a ∈ integralOverCoordLocalization St Kt Co, ∃ b ∈ integralOverCoordLocalization St Kt Co, b ≠ 0 ∧
    ¬ Statement.CompleteModels.IsNonunitIn (St : Set E) b ∧ z = a / b} ∧

  (∀ c ∈ Co, (α c ∈ Kt ∧ IsIntegral A (α c)) ∧ s c ∈ A ∧ s c ≠ 0 ∧ c = α c / s c ∧
    ∃ (u : E) (e : Fin r → ℕ), u ∈ St ∧ u ≠ 0 ∧ u⁻¹ ∈ St ∧ s c = u * ∏ i, xp i ^ e i) ∧

  (∀ σ : E ≃ₐ[K] E, ∀ c ∈ Co, σ c ∈ St ∨ (σ c ≠ 0 ∧ (σ c)⁻¹ ∈ St ∧
    ∃ (u : E) (e : Fin r → ℕ), u ∈ St ∧ u ≠ 0 ∧ u⁻¹ ∈ St ∧ σ (α c) = u * ∏ i, xp i ^ e i)) ∧

  (∀ j, ∃ c ∈ St, beta j = (∏ i, xp i) * c) ∧

  ∃ vt : E → ℝ, vt 1 = 1 ∧ (∀ a ∈ St, 0 ≤ vt a ∧ vt a ≤ 1) ∧
    (∀ a ∈ St, ∀ b ∈ St, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) ∧
    (∀ a ∈ St, Statement.CompleteModels.IsNonunitIn (St : Set E) a → vt a < 1) ∧ ∀ a ∈ A, vt a = wv a

def ExistsGoodModel (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  ∀ Cq : Ω → ℝ, S.IsCentreBoundAdmissible Cq → ∀ (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ),
    S.IsScaleChoice Ch Cq c s0 M γT → S.ChartMeetsRequirements Ch Cq c s0 M γT → (S.ParamResiduesZeroAndResidueDerivationNeZero → S.HasGoodResidueDerivation c γT) →
    (∀ ζ : Ω, ζ ^ S.kummerDegree c = 1 → ζ ∈ c.residueField) →
    (∃ (Co : Finset E) (α s : E → E), (Co : Set E) = S.chartCoords c (S.scaleExponent s0 M) ∧
      GaloisChartHypotheses S.affineRing (fun a => ‖S.residueEval a‖) Ch.idealGenerators (S.kummerExtension c) (S.chartInterKummer c (S.scaleExponent s0 M)) Co (S.chartMonomialCoord c) α s) ∧
    (∀ σ : E ≃ₐ[S.functionField] E, (∀ s, s ∈ S.chartInterKummer c (S.scaleExponent s0 M) ↔ σ s ∈ S.chartInterKummer c (S.scaleExponent s0 M)) →
      (∀ s ∈ S.chartInterKummer c (S.scaleExponent s0 M), σ s - s = 0 ∨ (σ s - s)⁻¹ ∉ S.chartInterKummer c (S.scaleExponent s0 M)) →
      (∀ i, σ (S.chartMonomialCoord c i) = S.chartMonomialCoord c i) → (∀ i : Fin S.dim, (i : ℕ) < S.numRoots →
        σ (S.scaledParam (S.scaleExponent s0 M) i) = S.scaledParam (S.scaleExponent s0 M) i) →
      ∀ h ∈ S.kummerExtension c, σ h = h) ∧
    (∀ i, S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧ S.chartMonomialCoord c i ^ S.kummerDegree c ∈ S.functionField) ∧
    (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.scaledParam (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ S.chartInterKummer c (S.scaleExponent s0 M) ∧
      S.scaledParam (S.scaleExponent s0 M) i ^ S.kummerDegree c ∈ S.functionField) ∧
    S.HasGoodParametersAtCenter Ch c (S.scaleExponent s0 M)

def AllStatementsHold (S : StrictHenselianSetting k Ω E) (Ch : ExpansionChoices S) : Prop :=
  S.IsStandard → Ch.IsValid → CoefficientFieldLifts S ∧ ValuationRingPreimageHenselian S ∧ MemScaledHenselizationForLargeExponents S ∧ ScaledHenselizationPassesDown S ∧ TowerDerivationsBoundedOnCharts S ∧ ChartScaledHenselizationIsRegular S ∧ ResidueDerivationExtension S Ch ∧ PrincipalPartApproximation S Ch ∧
    ScaledDerivationIsGood S Ch ∧ ChartRingContainsAffineRing S Ch ∧ GaloisClosureChartEtale S Ch ∧ ExistsGoodModel S Ch

end Foliation.Curves.LocalToGlobal
