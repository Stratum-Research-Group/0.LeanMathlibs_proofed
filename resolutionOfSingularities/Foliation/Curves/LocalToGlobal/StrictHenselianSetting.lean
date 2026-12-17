import Foliation.Curves.Local.BoundedCase.GoodChartStatements
import Foliation.Algebra.EssentiallyEtaleDefs

universe u

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations Local.ThickTowers Local.BoundedCase

section Local

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def IsHenselianLocalAt (H : Subalgebra k E) (P : Set E) : Prop :=
  ∃ _ : HenselianLocalRing H, ∀ h : H, h ∈ IsLocalRing.maximalIdeal H ↔ (h : E) ∈ P

noncomputable def henselizationIn (Osh : Subalgebra k E) (P : Set E) (C : Set E) : Subalgebra k E :=
  sInf {H | H ≤ Osh ∧ C ⊆ H ∧ IsHenselianLocalAt H P}

def IsHenselizationAt (S H : Subalgebra k E) (P : Set E) : Prop :=
  S ≤ H ∧ IsHenselianLocalAt H P ∧
    ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] [Algebra k B] (φ : S →ₐ[k] B),
      (∀ s : S, ((s : E) ∈ P → φ s ∈ IsLocalRing.maximalIdeal B) ∧ ((s : E) ∉ P → IsUnit (φ s))) →
      ∃! ψ : H →ₐ[k] B, (∀ h : H, (h : E) ∈ P → ψ h ∈ IsLocalRing.maximalIdeal B) ∧
        ∀ (s : S) (h : H), (s : E) = h → ψ h = φ s

noncomputable def localizationAt (S : Subalgebra k E) (P : Set E) : Subalgebra k E :=
  Algebra.adjoin k {z | ∃ a ∈ S, ∃ b ∈ S, b ∉ P ∧ z = a / b}

def logDerivations (R : Subalgebra k E) (bd : Set E) : Set (Derivation k E E) :=
  {θ | (∀ s ∈ R, θ s ∈ R) ∧ ∀ x ∈ bd, ∃ g ∈ R, θ x = x * g}

def MemMonomialMulLogDerivations (R : Subalgebra k E) (bd : Set E) (g : E) (θ : Derivation k E E) : Prop :=
  ∃ V ∈ logDerivations R bd, θ = g • V

end Local

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

structure StrictHenselianSetting (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    [Field E] [Algebra k E] where

  residueField : IntermediateField k Ω

  frame : MonomialFrame residueField

  thickTower : BlockTower Ω
  denseBlockLength : ℕ
  denseBlock : Fin denseBlockLength → Ω
  extendedTower : BlockTower Ω

  functionField : IntermediateField k E
  affineRing : Subalgebra k E
  centrePrime : Ideal affineRing
  localRing : Subalgebra k E

  residueMap : E → Ω

  dim : ℕ
  numRoots : ℕ
  rootDegree : ℕ

  regularParams : Fin dim → E

  kummerNormalization : Subalgebra k E

  strictHenselization : Subalgebra k E

  residueEval : E → Ω

  foliationDerivation : Derivation k E E

  divisorExponent : Fin dim → ℤ

  blockPosition : Fin dim → ℕ

  monomialCoordLift : Fin frame.valueRank → E
  transcendentalCoordLift : Fin frame.residueTrdeg → E
  towerCoordLift : extendedTower.Index → E

  block : Fin dim → ℕ
  connectionCoeff : Fin dim → Ω

namespace StrictHenselianSetting

variable (S : StrictHenselianSetting k Ω E)

abbrev CoordIndex := Fin S.frame.valueRank ⊕ Fin S.frame.residueTrdeg ⊕ S.extendedTower.Index

def residueCoord : S.CoordIndex → Ω
  | .inl i => S.frame.valueCoord i
  | .inr (.inl j) => S.frame.residueCoord j
  | .inr (.inr p) => S.extendedTower.elemAt p

def residueCoordLift : S.CoordIndex → E
  | .inl i => S.monomialCoordLift i
  | .inr (.inl j) => S.transcendentalCoordLift j
  | .inr (.inr p) => S.towerCoordLift p

noncomputable def liftField : IntermediateField k E := IntermediateField.adjoin k (Set.range S.residueCoordLift)

def liftFieldAlgClosure : Set E := {h | h ∈ S.strictHenselization ∧ IsAlgebraic S.liftField h}

noncomputable def residueEvalInv (a : Ω) : E := by
  classical exact if h : ∃ b, b ∈ S.liftFieldAlgClosure ∧ S.residueEval b = a then h.choose else 0

def liftSet (s : Set Ω) : Set E := {h | h ∈ S.liftFieldAlgClosure ∧ S.residueEval h ∈ s}

noncomputable def liftedMonomial (γ : ℝ) : E := S.residueEvalInv (S.frame.valuePow γ)

noncomputable def residueValuation (h : E) : EReal := addVal (S.residueEval h)

def positiveValuationSet : Set E := {h | ‖S.residueEval h‖ < 1}

def residueEvalKernel : Set E := {h | S.residueEval h = 0}

noncomputable def valuationRingLift : Set E := S.liftSet (normLeOneIn (algClosureInCompletion S.residueField))
noncomputable def valuationRingLiftAlgebra : Subalgebra k E := Algebra.adjoin k S.valuationRingLift

noncomputable def valuationRingPreimage : Subalgebra k E := Algebra.adjoin k {h | h ∈ S.strictHenselization ∧ ‖S.residueEval h‖ ≤ 1}

noncomputable def scaledParam (M : Fin S.dim → ℝ) (i : Fin S.dim) : E := S.regularParams i / S.liftedMonomial (M i)

noncomputable def valuationRingScaledHenselization (M : Fin S.dim → ℝ) : Subalgebra k E :=
  henselizationIn S.strictHenselization S.positiveValuationSet (S.valuationRingLift ∪ Set.range (S.scaledParam M))

noncomputable def subringScaledHenselization (Bq : Set Ω) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  henselizationIn S.strictHenselization S.positiveValuationSet (S.liftSet Bq ∪ Set.range (S.scaledParam M))

def constExponent (M0 : ℝ) : Fin S.dim → ℝ := fun _ => M0

def scaledParamIdeal (H : Subalgebra k E) (M : Fin S.dim → ℝ) : Ideal H :=
  Ideal.span {a | ∃ i, (a : E) = S.scaledParam M i}

def positiveValuationIdeal (H : Subalgebra k E) : Ideal H := Ideal.span {a | (a : E) ∈ S.positiveValuationSet}

noncomputable def chartRing (c : TowerChart S.frame S.extendedTower) : Set E := S.liftSet (c.stageRing S.extendedTower.numBlocks)

noncomputable def chartMonomialCoord (c : TowerChart S.frame S.extendedTower) (i : Fin S.frame.valueRank) : E := S.liftedMonomial (c.exponent i)

noncomputable def chartScaledHenselization (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  henselizationIn S.strictHenselization S.positiveValuationSet (S.chartRing c ∪ Set.range (S.scaledParam M))

noncomputable def chartBoundary (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Set E :=
  Set.range (S.chartMonomialCoord c) ∪ {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.scaledParam M i}

noncomputable def chartLogDerivations (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Set (Derivation k E E) :=
  logDerivations (S.chartScaledHenselization c M) (S.chartBoundary c M)

def maxIdealSqSet (H : Subalgebra k E) : Set E := {z | ∃ a : H, (a : E) = z ∧ a ∈ S.positiveValuationIdeal H ^ 2}

def IsGoodDerivation (H : Subalgebra k E) (θ : Derivation k E E) : Prop :=
  (∃ s ∈ H, ¬ ‖S.residueEval (θ s)‖ < 1) ∨
    ∀ N : ℕ, ∃ s ∈ H, ‖S.residueEval s‖ < 1 ∧ (⇑θ)^[N] s ∉ S.maxIdealSqSet H

def IsGoodChartLogDerivation (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) (θ : Derivation k E E) : Prop :=
  θ ∈ S.chartLogDerivations c M ∧ S.IsGoodDerivation (S.chartScaledHenselization c M) θ

def IsCoordDerivation (p : S.CoordIndex) (θ : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) : Prop :=
  ∀ (p' : S.CoordIndex) (s : algClosureInCompletion S.residueField), (s : Ω) = S.residueCoord p' →
    ((θ s : algClosureInCompletion S.residueField) : Ω) = if p = p' then (if p.isLeft then S.residueCoord p else 1) else 0

noncomputable def coordDerivation (p : S.CoordIndex) : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField) := by
  classical exact if h : ∃ θ, S.IsCoordDerivation p θ then h.choose else 0

def ActsViaResidueEval (θ : Derivation k E E) (V : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField)) : Prop :=
  ∀ h ∈ S.liftFieldAlgClosure, θ h ∈ S.liftFieldAlgClosure ∧ S.residueEval (θ h) = derivationToFun V (S.residueEval h)

noncomputable def coordDerivationLift (p : S.CoordIndex) : Derivation k E E := by
  classical exact
  if h : ∃ θ : Derivation k E E, S.ActsViaResidueEval θ (S.coordDerivation p) ∧ ∀ i, θ (S.regularParams i) = 0 then h.choose else 0

noncomputable def coordDerivationScaled (M : Fin S.dim → ℝ) (p : S.CoordIndex) : Derivation k E E := by
  classical exact
  if h : ∃ θ : Derivation k E E, S.ActsViaResidueEval θ (S.coordDerivation p) ∧ ∀ i, θ (S.scaledParam M i) = 0 then h.choose
  else 0

noncomputable def scaledParamDerivation (M : Fin S.dim → ℝ) (i : Fin S.dim) : Derivation k E E := by
  classical exact
  if h : ∃ θ : Derivation k E E, S.ActsViaResidueEval θ 0 ∧ ∀ j, θ (S.scaledParam M j) = if i = j then 1 else 0
  then h.choose else 0

noncomputable def normalizedDerivation : Derivation k E E := (∏ i, S.regularParams i ^ (-S.divisorExponent i)) • S.foliationDerivation

noncomputable def normalizingMonomial : E := ∏ i, S.regularParams i ^ S.divisorExponent i

noncomputable def derivCoordCoeff : S.CoordIndex → E
  | .inl i => S.normalizedDerivation (S.monomialCoordLift i) / S.monomialCoordLift i
  | .inr (.inl j) => S.normalizedDerivation (S.transcendentalCoordLift j)
  | .inr (.inr p) => S.normalizedDerivation (S.towerCoordLift p)

noncomputable def derivParamLogCoeff (i : Fin S.dim) : E := S.normalizedDerivation (S.regularParams i) / S.regularParams i
noncomputable def derivParam (l : Fin S.dim) : E := S.normalizedDerivation (S.regularParams l)

noncomputable def derivParamLogResidue (i : Fin S.dim) : Ω := S.residueEval (S.derivParamLogCoeff i)
noncomputable def derivParamResidue (l : Fin S.dim) : Ω := S.residueEval (S.derivParam l)

noncomputable def residueDerivation : Derivation k (algClosureInCompletion S.residueField) (algClosureInCompletion S.residueField) :=
  ∑ p, toAlgClosureInCompletion S.residueField (S.residueEval (S.derivCoordCoeff p)) • S.coordDerivation p

def ExistsNonzeroParamResidue : Prop := ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.derivParamResidue l ≠ 0
def ParamResiduesZeroAndResidueDerivationZero : Prop := ¬ S.ExistsNonzeroParamResidue ∧ S.residueDerivation = 0
def ParamResiduesZeroAndResidueDerivationNeZero : Prop := ¬ S.ExistsNonzeroParamResidue ∧ S.residueDerivation ≠ 0

noncomputable def minParamResidueValuation : EReal := ⨅ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) then addVal (S.derivParamResidue l) else ⊤

noncomputable def scaleExponent (s0 M : ℝ) (i : Fin S.dim) : ℝ := if (i : ℕ) < S.numRoots then 2 * M else M + S.blockPosition i * s0

noncomputable def monomialLogDerivative (Mi : ℝ) : Ω := derivationToFun S.residueDerivation (S.frame.valuePow Mi) / S.frame.valuePow Mi

noncomputable def blockLength (l : Fin S.dim) : ℕ :=
  (Finset.univ.filter fun l' : Fin S.dim => S.numRoots ≤ (l' : ℕ) ∧ S.block l' = S.block l).card

noncomputable def connectionMatrix (l l' : Fin S.dim) : Ω := by
  classical exact
  if S.numRoots ≤ (l : ℕ) ∧ S.numRoots ≤ (l' : ℕ) ∧ S.block l = S.block l' then
    (if S.blockPosition l' = S.blockPosition l + 1 then 1 else if S.blockPosition l + 1 = S.blockLength l then -S.connectionCoeff l' else 0)
  else 0

open Classical in

noncomputable def connectionSlope : EReal :=
  ⨅ l : Fin S.dim, if S.numRoots ≤ (l : ℕ) ∧ S.connectionCoeff l ≠ 0 then
    ((addValReal (S.connectionCoeff l) / ((S.blockLength l : ℝ) - S.blockPosition l) : ℝ) : EReal) else ⊤

open Classical in

noncomputable def minSlope : EReal :=
  min S.connectionSlope (⨅ i : Fin S.dim, if (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 then addVal (S.derivParamLogResidue i) else ⊤)

def lowerTowerField (j : ℕ) : IntermediateField k Ω :=
  IntermediateField.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ p : S.extendedTower.Index, p.1.val < j ∧ S.extendedTower.elemAt p = v})

def lowerTowerFieldLift (j : ℕ) : IntermediateField k E :=
  IntermediateField.adjoin k (Set.range S.monomialCoordLift ∪ Set.range S.transcendentalCoordLift ∪ {v | ∃ p : S.extendedTower.Index, p.1.val < j ∧ S.towerCoordLift p = v})

noncomputable def conjugates (F : IntermediateField k Ω) (a : Ω) : Set Ω := (minpoly F a).rootSet Ω

noncomputable def centreBound (Cq : Ω → ℝ) (d : S.extendedTower.Index → Ω × ℝ) : ℝ :=
  max 0 (⨆ p : S.extendedTower.Index, (d p).2 + Cq (d p).1)

noncomputable def errorExponent (C CTv s0 : ℝ) : ℝ := C + CTv + 2 * S.dim * |s0|

noncomputable def latticeIndex (c : TowerChart S.frame S.extendedTower) : ℕ :=
  sInf {N : ℕ | 0 < N ∧ ∀ γ ∈ c.lattice, (N : ℝ) * γ ∈ AddSubgroup.closure (Set.range fun j => addValReal (S.frame.valueCoord j))}

noncomputable def kummerDegree (c : TowerChart S.frame S.extendedTower) : ℕ := Nat.lcm S.rootDegree (S.latticeIndex c)

noncomputable def kummerExtension (c : TowerChart S.frame S.extendedTower) : IntermediateField S.functionField E :=
  IntermediateField.adjoin S.functionField
    ({ζ | ζ ^ S.kummerDegree c = 1} ∪ {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∪ Set.range (S.chartMonomialCoord c) ∪
      {v | ∃ p : S.extendedTower.Index, v ∈ (minpoly (S.lowerTowerFieldLift p.1.val) (S.residueEvalInv (c.center p))).rootSet E})

noncomputable def chartInterKummer (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  S.chartScaledHenselization c M ⊓ ((S.kummerExtension c).restrictScalars k).toSubalgebra

noncomputable def chartCoords (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Set E :=
  Set.range (fun j => S.residueEvalInv (S.frame.residueCoord j)) ∪ Set.range (S.chartMonomialCoord c) ∪ Set.range (fun p => S.residueEvalInv (c.normalizedCoord p)) ∪
    Set.range (S.scaledParam M)

noncomputable def chartPolynomialLocalization (c : TowerChart S.frame S.extendedTower) (M : Fin S.dim → ℝ) : Subalgebra k E :=
  localizationAt (Algebra.adjoin k (S.residueEvalInv '' (IntermediateField.adjoin k (Set.range S.frame.residueCoord) : Set Ω) ∪ S.chartCoords c M)) S.positiveValuationSet

def fractionSet (H : Subalgebra k E) : Set E := {z | ∃ a ∈ H, ∃ b ∈ H, b ≠ 0 ∧ z = a / b}

def IsUnitMulLaurentMonomial (H : Subalgebra k E) {ι : Type*} [Fintype ι] (x : ι → E) (f : E) : Prop :=
  ∃ v ∈ H, v ≠ 0 ∧ v⁻¹ ∈ H ∧ ∃ b : ι → ℤ, f = v * ∏ i, x i ^ b i

end StrictHenselianSetting

structure StrictHenselianSetting.IsStandard (S : StrictHenselianSetting k Ω E) : Prop where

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
  rootDegree_pos : 0 < S.rootDegree
  regularParams_pow_mem : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.regularParams i ^ S.rootDegree ∈ S.localRing

  kummerNormalization_eq : (S.kummerNormalization : Set E) =
    {h | h ∈ IntermediateField.adjoin S.functionField {v | ∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ v = S.regularParams i} ∧ IsIntegral S.localRing h}

  regularParams_mem : ∀ i, S.regularParams i ∈ S.kummerNormalization
  kummerNormalization_regular : ∃ _ : IsRegularLocalRing S.kummerNormalization,
    Ideal.span {a : S.kummerNormalization | ∃ i, (a : E) = S.regularParams i} = IsLocalRing.maximalIdeal S.kummerNormalization ∧
    ringKrullDim S.kummerNormalization = S.dim
  residueEval_mem_residueField : ∀ h ∈ S.kummerNormalization, S.residueEval h ∈ S.residueField

  regularParams_homogeneous : ∀ l, ∃ c ∈ S.functionField, ∃ a : Fin S.dim → ℤ, (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → a i = 0) ∧
    S.regularParams l = c * ∏ i, S.regularParams i ^ a i

  divisorExponent_eq_zero : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.divisorExponent l = 0
  blockPosition_eq_zero : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.blockPosition i = 0

  foliationDerivation_mem : ∀ h ∈ S.functionField, S.foliationDerivation h ∈ S.functionField
  foliationDerivation_ne_zero : ∃ h ∈ S.functionField, S.foliationDerivation h ≠ 0

  normalizedDerivation_mem : ∀ h ∈ S.kummerNormalization, S.normalizedDerivation h ∈ S.kummerNormalization
  normalizedDerivation_logarithmic : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → ∃ g ∈ S.kummerNormalization, S.normalizedDerivation (S.regularParams i) = S.regularParams i * g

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

  blockPosition_lt_and_injective_in_block : ¬ S.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.blockPosition l < S.blockLength l ∧
    ∀ l' : Fin S.dim, S.numRoots ≤ (l' : ℕ) → S.block l = S.block l' → S.blockPosition l = S.blockPosition l' → l = l'
  connectionCoeff_mem : ∀ l, S.connectionCoeff l ∈ S.residueField

  derivParam_expansion_connectionMatrix : ¬ S.ExistsNonzeroParamResidue → ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → ∃ b : Fin S.dim → E,
    (∀ l', b l' ∈ S.kummerNormalization ∧ S.residueEval (b l') = S.connectionMatrix l l') ∧
    ∃ (g : Fin S.dim → E) (h : Fin S.dim → Fin S.dim → E), (∀ i, g i ∈ S.kummerNormalization) ∧ (∀ i j, h i j ∈ S.kummerNormalization) ∧
      S.derivParam l = (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then b l' * S.regularParams l' else 0) +
        (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * g i else 0) + ∑ i, ∑ j, S.regularParams i * S.regularParams j * h i j
  blockPosition_eq_zero_of_existsNonzeroParamResidue : S.ExistsNonzeroParamResidue → ∀ l, S.blockPosition l = 0

  minSlope_ne_top : ¬ S.ExistsNonzeroParamResidue → (∀ h ∈ S.kummerNormalization, S.residueEval (S.normalizedDerivation h) = 0) → S.minSlope ≠ ⊤

structure ExpansionChoices (S : StrictHenselianSetting k Ω E) where

  derivCoordCoeffExpansion : S.CoordIndex → Fin S.dim → E
  derivParamLogCoeffExpansion : Fin S.dim → Fin S.dim → E
  derivParamExpansionBlock : Fin S.dim → Fin S.dim → E
  derivParamExpansionLinear : Fin S.dim → Fin S.dim → E
  derivParamExpansionQuadratic : Fin S.dim → Fin S.dim → Fin S.dim → E

  affineGenerators : Finset E
  numIdealGenerators : ℕ
  idealGenerators : Fin numIdealGenerators → E
  idealGeneratorCoeffs : Fin numIdealGenerators → Fin S.dim → E
  boundaryEquation : E
  boundaryExponent : Fin S.dim → ℕ
  paramIntegralityFactor : Fin S.dim → E
  coordNumDen : Finset E

  towerDenominator : S.extendedTower.Index → Ω → Ω

  monomialValuationBound : ℕ

  scaleConstant : ℝ
  minScale : ℝ
  requiredConstants : Finset Ω

namespace ExpansionChoices

variable {S : StrictHenselianSetting k Ω E} (Ch : ExpansionChoices S)

noncomputable def boundaryUnit : E := Ch.boundaryEquation / ∏ i, S.regularParams i ^ Ch.boundaryExponent i

noncomputable def residueNormalizedElements : Set E :=
  {Ch.boundaryUnit} ∪ {b | ∃ j, b = Ch.idealGenerators j ∧ S.residueEval (Ch.idealGenerators j) ≠ 0} ∪ Set.range Ch.paramIntegralityFactor ∪ (Ch.coordNumDen : Set E)

noncomputable def unscaledList : Set E := (Ch.affineGenerators : Set E) ∪ (fun s => s / S.residueEvalInv (S.residueEval s)) '' Ch.residueNormalizedElements

noncomputable def scaledListRaw : Set E :=
  {h | (∃ p, h = S.residueEvalInv (S.residueEval (S.derivCoordCoeff p))) ∨ (∃ p i, h = Ch.derivCoordCoeffExpansion p i) ∨
    (∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ h = S.residueEvalInv (S.derivParamLogResidue i)) ∨ (∃ i j, h = Ch.derivParamLogCoeffExpansion i j) ∨
    (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ h = S.residueEvalInv (S.derivParamResidue l)) ∨ (∃ l l', h = Ch.derivParamExpansionBlock l l') ∨
    (∃ l i, h = Ch.derivParamExpansionLinear l i) ∨ (∃ l l' l'', h = Ch.derivParamExpansionQuadratic l l' l'') ∨
    (∃ j i, S.residueEval (Ch.idealGenerators j) = 0 ∧ h = Ch.idealGeneratorCoeffs j i)}

noncomputable def requiredList : Set E := Ch.unscaledList ∪ (fun h => S.liftedMonomial Ch.scaleConstant * h) '' Ch.scaledListRaw

end ExpansionChoices

def IsHenselianNormalSubring (S : StrictHenselianSetting k Ω E) (Bq : Subalgebra k Ω) : Prop :=
  (Bq : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ IsDominatedHenselianSubring Bq ∧ IsIntegrallyClosed Bq

structure ExpansionChoices.IsValid {S : StrictHenselianSetting k Ω E} (Ch : ExpansionChoices S) : Prop where

  derivCoordCoeff_expansion : ∀ p, S.derivCoordCoeff p = S.residueEvalInv (S.residueEval (S.derivCoordCoeff p)) + ∑ i, S.regularParams i * Ch.derivCoordCoeffExpansion p i
  derivParamLogCoeff_expansion : ∀ i : Fin S.dim, (i : ℕ) < S.numRoots → S.derivParamLogCoeff i = S.residueEvalInv (S.derivParamLogResidue i) + ∑ j, S.regularParams j * Ch.derivParamLogCoeffExpansion i j
  derivParam_expansion : ∀ l : Fin S.dim, S.numRoots ≤ (l : ℕ) → S.derivParam l = S.residueEvalInv (S.derivParamResidue l) +
    (∑ l' : Fin S.dim, if S.numRoots ≤ (l' : ℕ) then Ch.derivParamExpansionBlock l l' * S.regularParams l' else 0) +
    (∑ i : Fin S.dim, if (i : ℕ) < S.numRoots then S.regularParams i * Ch.derivParamExpansionLinear l i else 0) +
    ∑ l' : Fin S.dim, ∑ l'' : Fin S.dim,
      if S.numRoots ≤ (l' : ℕ) ∧ S.numRoots ≤ (l'' : ℕ) then S.regularParams l' * S.regularParams l'' * Ch.derivParamExpansionQuadratic l l' l'' else 0
  coeffs_mem : (∀ p i, Ch.derivCoordCoeffExpansion p i ∈ S.strictHenselization) ∧ (∀ i j, Ch.derivParamLogCoeffExpansion i j ∈ S.strictHenselization) ∧ (∀ l i, Ch.derivParamExpansionLinear l i ∈ S.strictHenselization) ∧
    (∀ l l' l'', Ch.derivParamExpansionQuadratic l l' l'' ∈ S.strictHenselization) ∧ ∀ l l', Ch.derivParamExpansionBlock l l' ∈ S.liftFieldAlgClosure

  affineGenerators_spec : (Ch.affineGenerators : Set E) ⊆ S.affineRing ∧ Algebra.adjoin k (Ch.affineGenerators : Set E) = S.affineRing
  idealGenerators_mem : ∀ j, Ch.idealGenerators j ∈ S.affineRing

  idealGenerators_valuation : (∀ j, (1 : EReal) ≤ S.residueValuation (Ch.idealGenerators j)) ∧ ∃ j, S.residueValuation (Ch.idealGenerators j) = 1
  idealGeneratorCoeffs_spec : ∀ j, S.residueEval (Ch.idealGenerators j) = 0 → Ch.idealGenerators j = ∑ i, S.regularParams i * Ch.idealGeneratorCoeffs j i ∧ ∀ i, Ch.idealGeneratorCoeffs j i ∈ S.strictHenselization

  boundaryEquation_mem : Ch.boundaryEquation ∈ S.affineRing
  boundaryEquation_pow_mem_ideal : ∃ N : ℕ, 0 < N ∧ ∃ a : Fin Ch.numIdealGenerators → E, (∀ j, a j ∈ S.affineRing) ∧ Ch.boundaryEquation ^ N = ∑ j, a j * Ch.idealGenerators j

  boundaryEquation_eq_unit_mul : (∀ i : Fin S.dim, (i : ℕ) < S.numRoots → 0 < Ch.boundaryExponent i) ∧ (∀ i : Fin S.dim, S.numRoots ≤ (i : ℕ) → Ch.boundaryExponent i = 0) ∧
    Ch.boundaryUnit ∈ S.kummerNormalization ∧ Ch.boundaryUnit ≠ 0 ∧ Ch.boundaryUnit⁻¹ ∈ S.kummerNormalization

  paramIntegralityFactor_spec : ∀ i, Ch.paramIntegralityFactor i ∈ S.affineRing ∧ S.residueEval (Ch.paramIntegralityFactor i) ≠ 0 ∧ IsIntegral S.affineRing (Ch.paramIntegralityFactor i * S.regularParams i)

  coordNumDen_spec : (Ch.coordNumDen : Set E) ⊆ S.affineRing ∧ (∀ s ∈ Ch.coordNumDen, S.residueEval s ≠ 0) ∧
                  ∀ p : S.CoordIndex, ∃ a ∈ Ch.coordNumDen, ∃ b ∈ Ch.coordNumDen, S.residueCoordLift p = a / b

  towerDenominator_spec : ∀ (p : S.extendedTower.Index) (a : Ω),
                       Ch.towerDenominator p a ∈ Algebra.adjoin k ((S.lowerTowerField p.1.val : Set Ω) ∩
                         (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪ {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) ∧
                       Ch.towerDenominator p a ≠ 0 ∧ (IsAlgebraic (S.lowerTowerField p.1.val) a →
                         IsIntegral (Algebra.adjoin k (Set.range S.frame.valueCoord ∪ Set.range S.frame.residueCoord ∪
                           {v | ∃ q : S.extendedTower.Index, q.1.val < p.1.val ∧ S.extendedTower.elemAt q = v})) (Ch.towerDenominator p a * a))

  monomialValuationBound_spec : 0 < Ch.monomialValuationBound ∧ ∑ i, |addValReal (S.frame.valueCoord i)| < (Ch.monomialValuationBound : ℝ)

  scaleConstant_spec : Ch.scaleConstant ∈ divisibleValueGroup S.residueField ∧ 0 ≤ Ch.scaleConstant ∧ ∀ h ∈ Ch.scaledListRaw, 0 ≤ S.residueValuation (S.liftedMonomial Ch.scaleConstant * h)

  minScale_spec : Ch.minScale ∈ divisibleValueGroup S.residueField ∧ 0 ≤ Ch.minScale ∧ ∀ h ∈ Ch.requiredList, ∀ M : Fin S.dim → ℝ,
    (∀ i, M i ∈ divisibleValueGroup S.residueField ∧ Ch.minScale ≤ M i) → h ∈ S.valuationRingScaledHenselization M

  requiredConstants_spec : (Ch.requiredConstants : Set Ω) ⊆ normLeOneIn (algClosureInCompletion S.residueField) ∧ ∀ h ∈ Ch.requiredList, ∀ Bq : Subalgebra k Ω, IsHenselianNormalSubring S Bq →
    (Ch.requiredConstants : Set Ω) ⊆ Bq → h ∈ S.subringScaledHenselization Bq (S.constExponent Ch.minScale)

namespace StrictHenselianSetting

variable (S : StrictHenselianSetting k Ω E)

def NoNonzeroParamResidue : Prop := ¬ S.ExistsNonzeroParamResidue

noncomputable def goodnessExponent (s0 M : ℝ) : ℝ := by classical exact if S.ExistsNonzeroParamResidue then S.minParamResidueValuation.toReal - M else s0

noncomputable def residueDerivationLeadingCoeff : Ω := maxFrameCoeff S.frame S.residueDerivation

def monomialUnitList (Ch : ExpansionChoices S) : Set Ω :=
  {h | (∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ h = S.derivParamLogResidue i) ∨ (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ h = S.derivParamResidue l) ∨
    (∃ l l' : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.numRoots ≤ (l' : ℕ) ∧ h = S.residueEval (Ch.derivParamExpansionBlock l l')) ∨
    (S.NoNonzeroParamResidue ∧ ∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ h = S.connectionCoeff l) ∨ (∃ s ∈ Ch.residueNormalizedElements, h = S.residueEval s) ∨
    (S.ParamResiduesZeroAndResidueDerivationNeZero ∧ h = S.residueDerivationLeadingCoeff)}

noncomputable def baseChartExponents (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ) : Set ℝ :=
  let CTv := S.centreBound Cq c.dataPairs
  let C2v := S.errorExponent Ch.scaleConstant CTv s0

  {Ch.scaleConstant, CTv, |s0|, M} ∪ {N | ∃ p : S.extendedTower.Index, N = Cq (c.center p) ∨ N = CTv - c.radius p - Cq (c.center p)} ∪
    {N | ∃ i : Fin S.dim, N = S.scaleExponent s0 M i - Ch.minScale} ∪

  {N | S.ExistsNonzeroParamResidue ∧ ((∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.derivParamResidue l ≠ 0 ∧ N = addValReal (S.derivParamResidue l) - S.minParamResidueValuation.toReal) ∨
    N = M - S.minParamResidueValuation.toReal - Ch.scaleConstant - CTv)} ∪

  {N | S.NoNonzeroParamResidue ∧ ((∃ i : Fin S.dim, (i : ℕ) < S.numRoots ∧ S.derivParamLogResidue i ≠ 0 ∧ N = addValReal (S.derivParamLogResidue i) - s0) ∨
    (∃ l : Fin S.dim, S.numRoots ≤ (l : ℕ) ∧ S.connectionCoeff l ≠ 0 ∧ N = addValReal (S.connectionCoeff l) - ((S.blockLength l : ℝ) - S.blockPosition l) * s0) ∨
    N = M - C2v - s0 ∨ (S.ParamResiduesZeroAndResidueDerivationNeZero ∧ S.minSlope < (γT : EReal) ∧ N = γT - S.minSlope.toReal))} ∪

  {N | N = M - S.dim * |s0| - Ch.scaleConstant - 1 ∨
    (∃ j, S.residueEval (Ch.idealGenerators j) ≠ 0 ∧ N = addValReal (S.residueEval (Ch.idealGenerators j)) - 1) ∨
    (∃ i, N = |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound) ∨ N = 1 - ∑ i, |addValReal (S.frame.valueCoord i)| / Ch.monomialValuationBound}

def IsScaleChoice (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ) : Prop :=
  s0 ∈ divisibleValueGroup S.residueField ∧ M ∈ divisibleValueGroup S.residueField ∧
  (S.ExistsNonzeroParamResidue → s0 = 0) ∧ (S.ParamResiduesZeroAndResidueDerivationZero → (s0 : EReal) = S.minSlope) ∧
  (S.ParamResiduesZeroAndResidueDerivationNeZero → (s0 : EReal) = min S.minSlope (γT : EReal)) ∧
  0 < M ∧ Ch.minScale ≤ M - S.dim * |s0| ∧ Ch.scaleConstant + 1 < M - S.dim * |s0| ∧
  (S.ExistsNonzeroParamResidue → S.minParamResidueValuation + ((Ch.scaleConstant + S.centreBound Cq c.dataPairs : ℝ) : EReal) < (M : EReal)) ∧
  (S.NoNonzeroParamResidue → S.errorExponent Ch.scaleConstant (S.centreBound Cq c.dataPairs) s0 + s0 < M)

def ChartMeetsRequirements (Ch : ExpansionChoices S) (Cq : Ω → ℝ) (c : TowerChart S.frame S.extendedTower) (s0 M γT : ℝ) : Prop :=
  c.IsTowerChart ∧
  (Ch.requiredConstants : Set Ω) ⊆ c.stageRing S.extendedTower.numBlocks ∧
  (∀ h ∈ S.monomialUnitList Ch, h ≠ 0 → c.IsMonomialTimesUnit S.extendedTower.numBlocks (addValReal h) h) ∧
  (∀ p : S.extendedTower.Index, (∀ p' : S.CoordIndex,
      S.frame.valuePow (Cq (c.center p)) * derivationToFun (S.coordDerivation p') (c.center p) ∈ c.stageRing p.1.val) ∧
    S.frame.valuePow (Cq (c.center p)) ∈ c.stageRing 0) ∧
  (∀ p : S.extendedTower.Index, ∀ a' ∈ conjugates (S.lowerTowerField p.1.val) (c.center p), a' ≠ c.center p →
    c.IsMonomialTimesUnit p.1.val (addValReal (c.center p - a')) (c.center p - a') ∧ addValReal (c.center p - a') - c.radius p ∈ c.lattice ∧
    S.frame.valuePow |addValReal (c.center p - a') - c.radius p| ∈ c.stageRing 0) ∧
  (∀ p : S.extendedTower.Index, c.IsMonomialTimesUnit p.1.val (addValReal (Ch.towerDenominator p (c.center p))) (Ch.towerDenominator p (c.center p))) ∧
  (Ch.scaleConstant ∈ c.lattice ∧ S.centreBound Cq c.dataPairs ∈ c.lattice ∧ Ch.minScale ∈ c.lattice ∧ M ∈ c.lattice ∧ s0 ∈ c.lattice ∧
    (S.ParamResiduesZeroAndResidueDerivationNeZero → γT ∈ c.lattice) ∧ (1 : ℝ) ∈ c.lattice) ∧
  ∀ N ∈ S.baseChartExponents Ch Cq c s0 M γT, S.frame.valuePow N ∈ c.stageRing 0

def IsCentreBoundAdmissible (Cq : Ω → ℝ) : Prop :=
  ∀ a : Ω, Cq a ∈ divisibleValueGroup S.residueField ∧ 0 ≤ Cq a ∧ ∀ p' : S.CoordIndex, derivationToFun (S.coordDerivation p') a ≠ 0 →
    -addValReal (derivationToFun (S.coordDerivation p') a) ≤ Cq a

def HasGoodResidueDerivation (c : TowerChart S.frame S.extendedTower) (γT : ℝ) : Prop :=
  ∃ γC : ℝ, γC ∈ divisibleValueGroup S.residueField ∧ γC ∈ c.lattice ∧ γT = γC + addValReal S.residueDerivationLeadingCoeff ∧
    ∃ θ : Derivation k (S.extendedTower.stageField S.frame S.extendedTower.numBlocks) (S.extendedTower.stageField S.frame S.extendedTower.numBlocks),
      (∀ h : S.extendedTower.stageField S.frame S.extendedTower.numBlocks, (θ h : Ω) = S.frame.valuePow (-γC) * derivationToFun S.residueDerivation (h : Ω) / S.residueDerivationLeadingCoeff) ∧
      IsGoodLogDerivation c θ

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
