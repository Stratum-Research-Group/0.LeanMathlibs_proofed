import Foliation.AllRanks.Local.Splitting.AlgebroidModules
import Foliation.AllRanks.Local.Slicing.Defs
import Foliation.Curves.Local.NormalModule.ConnectionOnNormalModuleDefs

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

section Res

variable (D : UniformizationData k Ω E)

def nonunitSet : Set E := {z | IsInMaximalIdeal D.boundaryNormalization z}

def IsResidue (z : E) (w : Ω) : Prop :=
  ∃ a b : D.A, b ∉ D.supportPrime ∧ IsInMaximalIdeal D.boundaryNormalization (z - (a : E) / (b : E)) ∧ w = D.ρ a / D.ρ b

def PreservesMaxIdeal (X : Derivation k E E) : Prop := ∀ z, IsInMaximalIdeal D.boundaryNormalization z → IsInMaximalIdeal D.boundaryNormalization (X z)

def IsResidueDerivation (X : Derivation k E E) (δ : Derivation k Ω Ω) : Prop :=
  δ ∈ Curves.Local.Derivations.boundedDerivations k Ω ∧ ∀ z ∈ D.boundaryNormalization, ∀ w w' : Ω, IsResidue D z w → IsResidue D (X z) w' → δ w = w'

def ImageLiesInContinuous : Prop := ∀ X : Derivation k E E, IsFoliationLogDerivation D X → PreservesMaxIdeal D X ∧ ∃ δ, IsResidueDerivation D X δ

def IsInIsotropyIdeal (Y : Derivation k E E) : Prop :=
  IsFoliationLogDerivation D Y ∧ (∀ z ∈ D.boundaryNormalization, IsInMaximalIdeal D.boundaryNormalization (Y z)) ∧ ∀ i, IsInMaximalIdeal D.boundaryNormalization (Y (D.n i) / D.n i)

def rationalExponents : AddSubgroup (Fin D.numBoundary → ℤ) := AddSubgroup.closure {β | laurentMonomial D.n β ∈ D.K}

abbrev KummerGradingGroup : Type := (Fin D.numBoundary → ℤ) ⧸ rationalExponents D

def gradingDegree (β : Fin D.numBoundary → ℤ) : KummerGradingGroup D := QuotientAddGroup.mk β

def nonunitSpan : Ideal D.boundaryNormalization := Ideal.span {a | ¬ IsUnit a}

def maxSqAddBoundaryIdeal : Ideal D.boundaryNormalization := nonunitSpan D ^ 2 ⊔ Ideal.span {a : D.boundaryNormalization | (a : E) ∈ Set.range D.n}

def MemMaxSqAddBoundary (z : E) : Prop := ∃ w ∈ maxSqAddBoundaryIdeal D, (w : E) = z

structure IsHomogeneousParameterCompletion {e' : ℕ} (nl : Fin e' → E) (bl : Fin e' → Fin D.numBoundary → ℤ) : Prop where
  isHomogeneous : ∀ l, IsHomogeneousOfDegree D (bl l) (nl l)
  mem_maxIdeal : ∀ l, IsInMaximalIdeal D.boundaryNormalization (nl l)
  isRegularSystem : ∃ _ : IsRegularLocalRing D.boundaryNormalization, ∃ (nb : Fin D.numBoundary → D.boundaryNormalization) (lb : Fin e' → D.boundaryNormalization),
    (∀ i, (nb i : E) = D.n i) ∧ (∀ l, (lb l : E) = nl l) ∧
    Ideal.span (Set.range nb ∪ Set.range lb) = maximalIdeal D.boundaryNormalization ∧
    (((D.numBoundary + e' : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim D.boundaryNormalization

end Res

section Basis

variable (D : UniformizationData k Ω E)

structure IsHomogeneousBasis {ρ : ℕ} (X : Fin ρ → Derivation k E E) (al : Fin ρ → Fin D.numBoundary → ℤ) : Prop where
  inTTxi : ∀ j, IsFoliationLogDerivation D (X j)
  isHomogeneous : ∀ j, IsHomogeneousDerivation D (al j) (X j)
  spans : ∀ Y, IsFoliationLogDerivation D Y → ∃ c : Fin ρ → E, (∀ j, c j ∈ D.boundaryNormalization) ∧ Y = ∑ j, c j • X j
  linearIndependent : ∀ c : Fin ρ → E, ∑ j, c j • X j = 0 → ∀ j, c j = 0

def HasResidueCoordinates {ρ : ℕ} (X : Fin ρ → Derivation k E E) (Y : Derivation k E E) (g : Fin ρ → Ω) : Prop :=
  ∃ c : Fin ρ → E, (∀ j, c j ∈ D.boundaryNormalization) ∧ Y = ∑ j, c j • X j ∧ ∀ j, IsResidue D (c j) (g j)

def IsBasisOfFirstNormalModule {c2 : ℕ} (om : Fin c2 → Curves.Local.NormalModule.DerivationDual k (algClosureInCompletion D.residueField) Ω) : Prop :=
  (∀ a, om a ∈ Curves.Local.NormalModule.normalSubmodule D.residueField) ∧ LinearIndependent Ω om ∧
    ∀ ω ∈ Curves.Local.NormalModule.normalSubmodule D.residueField, ω ∈ Submodule.span Ω (Set.range om)

def IsResidueStructureConstants {ρ : ℕ} (X : Fin ρ → Derivation k E E) (cst : Fin ρ → Fin ρ → Fin ρ → Ω) : Prop :=
  ∀ a b, ∃ c : Fin ρ → E, (∀ m, c m ∈ D.boundaryNormalization) ∧ ⁅X a, X b⁆ = ∑ m, c m • X m ∧ ∀ m, IsResidue D (c m) (cst a b m)

def IsResidueBoundaryCoefficients {ρ : ℕ} (X : Fin ρ → Derivation k E E) (ab : Fin ρ → Fin D.numBoundary → Ω) : Prop :=
  ∀ a i, IsResidue D (X a (D.n i) / D.n i) (ab a i)

def IsConnectionMatrixFirstNormal {ρ c2 : ℕ} (anc : Fin ρ → Derivation k Ω Ω) (om : Fin c2 → Curves.Local.NormalModule.DerivationDual k (algClosureInCompletion D.residueField) Ω)
    (B1 : Fin ρ → Matrix (Fin c2) (Fin c2) Ω) : Prop :=
  ∀ j, ∃ (Dj : Derivation k (algClosureInCompletion D.residueField) (algClosureInCompletion D.residueField)) (hext : Curves.Local.NormalModule.ExtendsDerivation Dj (anc j)),
    ∀ a, Curves.Local.NormalModule.lieDeriv hext (om a) = ∑ b, B1 j a b • om b

def IsConnectionMatrixSecondNormal {ρ e' : ℕ} (X : Fin ρ → Derivation k E E) (nl : Fin e' → E) (B2 : Fin ρ → Matrix (Fin e') (Fin e') Ω) :
    Prop :=
  ∀ j l, ∃ b : Fin e' → E, (∀ l', b l' ∈ D.boundaryNormalization) ∧ MemMaxSqAddBoundary D (X j (nl l) - ∑ l', b l' * nl l') ∧
    ∀ l', IsResidue D (b l') (B2 j l l')

end Basis

structure FrameAndBasisChoice (D : UniformizationData k Ω E) (ρ : ℕ) where
  frameOfResidueField : MonomialFrame D.residueField
  basis : Fin ρ → Derivation k E E
  basisDegree : Fin ρ → Fin D.numBoundary → ℤ
  complementLength : ℕ
  complement : Fin complementLength → E
  complementDegree : Fin complementLength → Fin D.numBoundary → ℤ
  firstNormalRank : ℕ
  firstNormalBasis : Fin firstNormalRank → Curves.Local.NormalModule.DerivationDual k (algClosureInCompletion D.residueField) Ω

namespace FrameAndBasisChoice

variable {D : UniformizationData k Ω E} {ρ : ℕ} (ch : FrameAndBasisChoice D ρ)

structure IsAdmissible (n : ℕ) : Prop where
  isValid : D.IsValid n ρ
  conventions : D.StandingConventions
  isStandardFrame : IsStandardFramedSetup D.residueField ch.frameOfResidueField
  isHomogeneousBasis : IsHomogeneousBasis D ch.basis ch.basisDegree
  isParameterCompletion : IsHomogeneousParameterCompletion D ch.complement ch.complementDegree
  isFirstNormalBasis : IsBasisOfFirstNormalModule D ch.firstNormalBasis

def basisDegreeClass (j : Fin ρ) : KummerGradingGroup D := gradingDegree D (ch.basisDegree j)

def complementDegreeClass (l : Fin ch.complementLength) : KummerGradingGroup D := gradingDegree D (ch.complementDegree l)

end FrameAndBasisChoice

structure ResidueAlgebroidData (ρ r' c2 e' : ℕ) where
  anchor : Fin ρ → Derivation k Ω Ω
  structureConstants : Fin ρ → Fin ρ → Fin ρ → Ω
  boundaryCoefficients : Fin ρ → Fin r' → Ω
  firstConnectionMatrix : Fin ρ → Matrix (Fin c2) (Fin c2) Ω
  secondConnectionMatrix : Fin ρ → Matrix (Fin e') (Fin e') Ω

namespace ResidueAlgebroidData

variable {ρ r' c2 e' : ℕ} (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ r' c2 e')

abbrev toAlgebroid : AlgebroidData k Ω := ⟨ρ, r', bd.anchor, bd.structureConstants, bd.boundaryCoefficients⟩

abbrev firstNormalModule : AlgebroidModule bd.toAlgebroid := ⟨c2, bd.firstConnectionMatrix⟩

abbrev secondNormalModule : AlgebroidModule bd.toAlgebroid := ⟨e', bd.secondConnectionMatrix⟩

structure IsOfChoice {D : UniformizationData k Ω E} {ρ : ℕ} (ch : FrameAndBasisChoice D ρ)
    (bd : ResidueAlgebroidData (k := k) (Ω := Ω) ρ D.numBoundary ch.firstNormalRank ch.complementLength) : Prop where
  isResidueDerivation : ∀ j, IsResidueDerivation D (ch.basis j) (bd.anchor j)
  isStructureConstants : IsResidueStructureConstants D ch.basis bd.structureConstants
  isBoundaryCoefficients : IsResidueBoundaryCoefficients D ch.basis bd.boundaryCoefficients
  isFirstConnection : IsConnectionMatrixFirstNormal D bd.anchor ch.firstNormalBasis bd.firstConnectionMatrix
  isSecondConnection : IsConnectionMatrixSecondNormal D ch.basis ch.complement bd.secondConnectionMatrix

end ResidueAlgebroidData

section Concl

variable (D : UniformizationData k Ω E)

def HasRationalGoodChart : Prop := ∃ C : RationalChart D, C.IsOfRationalType ∧ C.IsFreeStronglyGood

def IsSlicingWitness (C : RationalChart D) (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c) : Prop :=
  C.IsOfRationalType ∧ IsTowerChart C ∧ IsHomogeneousDerivation D al X ∧ IsFoliationLogDerivation D X ∧ IsLogDerivation C.R (chartBoundary C) (C.laurentMonomial (-cg) • X) ∧
    IsUnitIn C.R (C.laurentMonomial (-cg) * X (C.u p0)) ∧
    (C.center p0 ≠ 0 → ∀ a' ∈ (centrePolynomialRoots C) p0, a' ≠ C.center p0 →
      ∃ w : C.R, IsUnit w ∧ ∃ b : Fin C.r → ℤ, C.center p0 - a' = (w : E) * C.laurentMonomial b ∧ (monomialValue C) b ≤ (monomialValue C) (C.radiusExponent p0))

def SlicingLemmaAt (n ρ : ℕ) : Prop :=
  ∀ (C : RationalChart D) (X : Derivation k E E) (al : Fin D.numBoundary → ℤ) (cg : Fin C.r → ℤ) (p0 : Fin C.c),
    SlicingHypotheses n ρ D C X al cg p0 → IsTowerChart C → HasRationalGoodChart D

theorem slicingHypotheses_of_isSlicingWitness {n ρ : ℕ} {C : RationalChart D} {X : Derivation k E E} {al : Fin D.numBoundary → ℤ} {cg : Fin C.r → ℤ}
    {p0 : Fin C.c} (hn : 2 ≤ n) (hρ : 1 ≤ ρ) (hv : D.IsValidWithoutDensity n ρ) (hc : D.StandingConventions)
    (h : IsSlicingWitness D C X al cg p0) : SlicingHypotheses n ρ D C X al cg p0 ∧ IsTowerChart C :=
  ⟨⟨hn, hρ, hv, hc, h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩, h.2.1⟩

end Concl

end Foliation.AllRanks.Local.LieAlgebroid
