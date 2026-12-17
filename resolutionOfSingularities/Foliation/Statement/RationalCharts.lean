import Mathlib
import Foliation.Curves.Local.Derivations.ValuedFieldChartDefinitions
import Foliation.CodimOne.PowerSeries.LogFormsAndFrames
import Foliation.CodimOne.Local.Statement.AdmissibleRingsAndCharts
import Foliation.Curves.GlobalStep.ModelsAndDeltaDivisor
import Foliation.Curves.GlobalStep.GradedVarietyWithBoundaryDefs
import Foliation.Statement.LogCanonicalModification
import Foliation.Algebra.EssentiallyEtaleDefs
namespace Foliation.Statement end Foliation.Statement

universe u

namespace Foliation.Statement.RationalCharts

open IsLocalRing Curves.Local.Derivations CodimOne.PowerSeries

section GEN

variable {k : Type*} [Field k] {O : Type*} [CommRing O] [Algebra k O] [IsLocalRing O]

def IsSingularDerivationIn (TT : Submodule O (Derivation k O O)) (X : Derivation k O O) : Prop :=
  X ∈ TT ∧ ∀ f : O, X f ∈ maximalIdeal O

def IsInvariantCotangentElt (TT : Submodule O (Derivation k O O)) (f : O) : Prop :=
  f ∈ maximalIdeal O ∧ ∀ X ∈ TT, X f ∈ maximalIdeal O

def IsSingularDerivationBasis (TT : Submodule O (Derivation k O O)) {s : ℕ} (X : Fin s → Derivation k O O) : Prop :=
  (∀ j, IsSingularDerivationIn TT (X j)) ∧
    (∀ Y, IsSingularDerivationIn TT Y → ∃ b : Fin s → O, Y - ∑ j, b j • X j ∈ (maximalIdeal O) • TT) ∧
    ∀ b : Fin s → O, ∑ j, b j • X j ∈ (maximalIdeal O) • TT → ∀ j, b j ∈ maximalIdeal O

def IsInvariantCotangentBasis (TT : Submodule O (Derivation k O O)) {c : ℕ} (f : Fin c → O) : Prop :=
  (∀ i, IsInvariantCotangentElt TT (f i)) ∧
    (∀ g, IsInvariantCotangentElt TT g → ∃ b : Fin c → O, g - ∑ i, b i * f i ∈ maximalIdeal O ^ 2) ∧
    ∀ b : Fin c → O, ∑ i, b i * f i ∈ maximalIdeal O ^ 2 → ∀ i, b i ∈ maximalIdeal O

def IsStronglyGood (TT : Submodule O (Derivation k O O)) : Prop :=
  ∃ (s c : ℕ) (X : Fin s → Derivation k O O) (f : Fin c → O) (a : Fin s → Fin c → Fin c → O),
    IsSingularDerivationBasis TT X ∧ IsInvariantCotangentBasis TT f ∧
    (∀ j i, X j (f i) - ∑ l, a j i l * f l ∈ maximalIdeal O ^ 2) ∧
    ∀ cv : Fin s → AlgebraicClosure (ResidueField O), cv ≠ 0 →
      ¬ IsNilpotent (∑ j, cv j • Matrix.of (fun i l : Fin c =>
        algebraMap (ResidueField O) (AlgebraicClosure (ResidueField O)) (residue O (a j i l))))

end GEN

section Fol

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

def extendedFoliation (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) : Submodule E (Derivation k E E) :=
  Submodule.span E {θ | ∃ D ∈ F, ∀ a : K, θ (a : E) = ((D a : K) : E)}

def foliationOn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) :
    Submodule O (Derivation k O O) where
  carrier := {V | ∃ θ ∈ extendedFoliation K F, ∀ s : O, θ (s : E) = ((V s : O) : E)}
  add_mem' := by
    rintro V W ⟨θ, hθ, h⟩ ⟨η, hη, h'⟩
    exact ⟨θ + η, Submodule.add_mem _ hθ hη, fun s => by simp [h, h']⟩
  zero_mem' := ⟨0, Submodule.zero_mem _, fun s => by simp⟩
  smul_mem' := by
    rintro c V ⟨θ, hθ, h⟩
    exact ⟨(c : E) • θ, Submodule.smul_mem _ _ hθ, fun s => by simp [h]⟩

def logFoliationOn (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {ι : Type*}
    (x : ι → O) : Submodule O (Derivation k O O) :=
  logDerivations k O x ⊓ foliationOn K F O

def IsFreeStronglyGoodAt (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {ι : Type*}
    (x : ι → O) : Prop :=
  ∃ _ : IsLocalRing O, Module.Free O (logFoliationOn K F O x) ∧ Module.Finite O (logFoliationOn K F O x) ∧ IsStronglyGood (logFoliationOn K F O x)

def localizationAt (S : Subalgebra k E) (M : Ideal S) : Subalgebra k E :=
  Algebra.adjoin k {z | ∃ a b : S, b ∉ M ∧ z = (a : E) / (b : E)}

def kummerExtension (K : IntermediateField k E) {r' : ℕ} (n : Fin r' → E) (m : ℕ) : IntermediateField k E :=
  (IntermediateField.adjoin K (Set.range n ∪ {z : E | z ^ m = 1})).restrictScalars k

def kummerNormalization (K : IntermediateField k E) (O : Subalgebra k E) {r' : ℕ} (n : Fin r' → E) (m : ℕ) : Subalgebra k E :=
  (integralClosure O E).restrictScalars k ⊓ (kummerExtension K n m).toSubalgebra

def IsWeakKummerData (K : IntermediateField k E) (O : Subalgebra k E) {r' : ℕ} (G n : Fin r' → E) (m : ℕ) : Prop :=
  0 < m ∧ (∀ i, G i ∈ O) ∧ (∀ i, n i ^ m = G i) ∧
    ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal →
      ∃ _ : IsRegularLocalRing (localizationAt (kummerNormalization K O n m) M), ∃ nb : Fin r' → localizationAt (kummerNormalization K O n m) M,
        (∀ i, (nb i : E) = n i) ∧ CodimOne.Local.Statement.IsPartOfRegularSystem nb

def IsFreeStronglyGoodAfterKummer (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {r' : ℕ}
    (n : Fin r' → E) (m : ℕ) : Prop :=
  ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal →
    ∃ nb : Fin r' → localizationAt (kummerNormalization K O n m) M, (∀ i, (nb i : E) = n i) ∧ IsFreeStronglyGoodAt K F (localizationAt (kummerNormalization K O n m) M) nb

def IsWeaklyVeryGood (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {r' : ℕ}
    (G n : Fin r' → E) (m : ℕ) : Prop :=
  IsWeakKummerData K O G n m ∧ IsFreeStronglyGoodAfterKummer K F O n m

def IsStronglyVeryGood (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (O : Subalgebra k E) {r' : ℕ}
    (G n : Fin r' → E) (m : ℕ) (fπ : E) : Prop :=
  IsWeaklyVeryGood K F O G n m ∧ ∃ a : Fin r' → ℕ, (∀ i, 0 < a i) ∧
    ∀ M : Ideal (kummerNormalization K O n m), M.IsMaximal →
      ∃ w ∈ localizationAt (kummerNormalization K O n m) M, w⁻¹ ∈ localizationAt (kummerNormalization K O n m) M ∧ fπ = w * ∏ i, n i ^ a i

end Fol

structure UniformizationData (k Ω E : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] where
  K : IntermediateField k E
  F : Submodule K (Derivation k K K)
  A : Subalgebra k E
  supportPrime : Ideal A
  numBoundary : ℕ
  rootOrder : ℕ
  G : Fin numBoundary → E
  n : Fin numBoundary → E
  ρ : A →ₐ[k] Ω
  monomials : Finset A
  positiveValues : Finset ℝ
  divisorEquations : Finset A

namespace UniformizationData

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable (D : UniformizationData k Ω E)

def localRing : Subalgebra k E := Algebra.adjoin k {z | ∃ a b : D.A, b ∉ D.supportPrime ∧ z = (a : E) / (b : E)}

def adjoinBoundary : IntermediateField k E := (IntermediateField.adjoin D.K (Set.range D.n)).restrictScalars k

def boundaryNormalization : Subalgebra k E := (integralClosure D.localRing E).restrictScalars k ⊓ D.adjoinBoundary.toSubalgebra

def residueField : IntermediateField k Ω := IntermediateField.adjoin k (Set.range D.ρ)

noncomputable def residueValue (a : D.A) : ℝ := addValReal (D.ρ a)

def IsHomogeneous (z : E) : Prop := ∃ k₀ ∈ D.K, ∃ al : Fin D.numBoundary → ℤ, z = k₀ * ∏ i, D.n i ^ al i

def IsNormalized : Prop :=
  ∃ _ : IsLocalRing D.boundaryNormalization, ∀ z : D.boundaryNormalization, ∃ a : D.boundaryNormalization, (a : E) ∈ D.localRing ∧ z - a ∈ maximalIdeal D.boundaryNormalization

structure IsValidWithoutGoodOrDensity (n ρ : ℕ) : Prop where

  isAlgClosed : IsAlgClosed E
  isAlgebraic : Algebra.IsAlgebraic D.K E

  K_fg : D.K.FG
  trdeg_eq : Algebra.trdeg k D.K = n

  finrank_F : Module.finrank D.K D.F = ρ
  F_lie_closed : ∀ X ∈ D.F, ∀ Y ∈ D.F, ⁅X, Y⁆ ∈ D.F

  A_subset_K : (D.A : Set E) ⊆ D.K
  A_fg : D.A.FG
  K_eq_fractions : ∀ x ∈ D.K, ∃ a ∈ D.A, ∃ b ∈ D.A, b ≠ 0 ∧ x = a / b
  A_isIntegrallyClosed : IsIntegrallyClosed D.A

  supportPrime_isPrime : D.supportPrime.IsPrime

  isWeakKummerData : IsWeakKummerData D.K D.localRing D.G D.n D.rootOrder

  isNormalized : D.IsNormalized

  ker_ρ : RingHom.ker D.ρ = D.supportPrime
  norm_le_one : ∀ a, ‖D.ρ a‖ ≤ 1

  norm_algebraMap_eq_one : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1
  exists_norm_ne_one : ∃ a ∈ D.residueField, a ≠ 0 ∧ ‖a‖ ≠ 1
  algClosedΩ : IsAlgClosed Ω
  completeSpace : CompleteSpace Ω

  monomials_not_mem_supportPrime : ∀ a ∈ D.monomials, a ∉ D.supportPrime
  positiveValues_mem_divisibleValueGroup : ∀ γ ∈ D.positiveValues, γ ∈ divisibleValueGroup D.residueField ∧ 0 < γ
  divisorEquations_mem_supportPrime : ∀ a ∈ D.divisorEquations, a ∈ D.supportPrime

structure IsValidWithoutDensity (n ρ : ℕ) : Prop extends D.IsValidWithoutGoodOrDensity n ρ where

  isFreeStronglyGoodAfterKummer : IsFreeStronglyGoodAfterKummer D.K D.F D.localRing D.n D.rootOrder

def IsValid (n ρ : ℕ) : Prop := D.IsValidWithoutDensity n ρ ∧ IsCompletedAlgClosureSetup D.residueField

def StandingConventions : Prop :=
  (∀ i, ∃ s ∈ D.monomials, IsIntegral D.A ((s : E) * D.n i)) ∧
    ∃ g ∈ D.monomials, ‖D.ρ g‖ < 1 ∧ D.residueValue g ∈ D.positiveValues

def BoundaryNormalizationIsRegular : Prop :=
  ∃ _ : IsRegularLocalRing D.boundaryNormalization, ∃ nb : Fin D.numBoundary → D.boundaryNormalization, (∀ i, (nb i : E) = D.n i) ∧
    CodimOne.Local.Statement.IsPartOfRegularSystem nb ∧ IsFreeStronglyGoodAt D.K D.F D.boundaryNormalization nb ∧
    ∃ (e : ℕ) (nl : Fin e → D.boundaryNormalization), (∀ l, D.IsHomogeneous (nl l)) ∧
      Ideal.span (Set.range nb ∪ Set.range nl) = maximalIdeal D.boundaryNormalization ∧
      (((D.numBoundary + e : ℕ) : ℕ∞) : WithBot ℕ∞) = ringKrullDim D.boundaryNormalization

def withLists (Mon' : Finset D.A) (Pos' : Finset ℝ) (Div' : Finset D.A) : UniformizationData k Ω E :=
  { D with monomials := Mon', positiveValues := Pos', divisorEquations := Div' }

end UniformizationData

def _root_.Foliation.Statement.BoundaryNormalizationIsRegularOfValid : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E) (n ρ : ℕ), D.IsValidWithoutDensity n ρ → D.BoundaryNormalizationIsRegular

section Chart

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def IsHenselizationAtOrigin (κ : IntermediateField k E) (R : Subalgebra k E) {V : Type*} (y : V → R) : Prop :=
  (∀ c ∈ κ, c ∈ R) ∧ ∃ _ : HenselianLocalRing R, (∀ v, y v ∈ maximalIdeal R) ∧
    Ideal.span (Set.range y) = maximalIdeal R ∧
    ∀ (B : Type u) [CommRing B] [HenselianLocalRing B] [Algebra κ B] (b : V → B), (∀ v, b v ∈ maximalIdeal B) →
      ∃! ψ : R →+* B, (∀ (c : κ) (h : (c : E) ∈ R), ψ ⟨c, h⟩ = algebraMap κ B c) ∧ ∀ v, ψ (y v) = b v

structure RationalChart (D : UniformizationData k Ω E) where
  κ : IntermediateField k E
  d : ℕ
  transcendenceBasis : Fin d → E
  R : Subalgebra k E
  r : ℕ
  c : ℕ
  monomialParam : Fin r → R
  boundaryParam : Fin D.numBoundary → R
  u : Fin c → R
  toAmbient : R →ₐ[k] Ω
  chartRootOrder : ℕ
  x : Fin r → E
  monomialExponent : Fin r → Fin r → ℤ
  boundaryExponent : Fin D.numBoundary → Fin r → ℤ
  y : Fin c → E
  center : Fin c → E
  radiusExponent : Fin c → Fin r → ℤ
  numCenterParams : Fin c → ℕ
  centerParam : (p : Fin c) → Fin (numCenterParams p) → E
  centerPoly : (p : Fin c) → Polynomial (Algebra.adjoin k (Set.range (centerParam p)))

namespace RationalChart

variable {D : UniformizationData k Ω E} (C : RationalChart D)

def vars : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → C.R
  | .inl i => C.monomialParam i
  | .inr (.inl i) => C.boundaryParam i
  | .inr (.inr p) => C.u p

def boundary : Fin C.r ⊕ Fin D.numBoundary → C.R
  | .inl i => C.monomialParam i
  | .inr i => C.boundaryParam i

def laurentMonomial (b : Fin C.r → ℤ) : E := ∏ j, ((C.monomialParam j : C.R) : E) ^ b j

def monomial (b : Fin C.r → ℕ) : E := ∏ j, ((C.monomialParam j : C.R) : E) ^ b j

def IsUnitMulMonomial (z : E) : Prop := ∃ w : C.R, IsUnit w ∧ ∃ b : Fin C.r → ℕ, z = (w : E) * C.monomial b

def IsUnitMulLaurentMonomial (z : E) : Prop := ∃ w : C.R, IsUnit w ∧ ∃ b : Fin C.r → ℤ, z = (w : E) * C.laurentMonomial b

def MemLocalizationAwayXPrime (z : E) : Prop := ∃ N : ℕ, (∏ j, ((C.monomialParam j : C.R) : E)) ^ N * z ∈ C.R

open Classical in

noncomputable def epsExtended (z : E) : Ω := if h : z ∈ C.R then C.toAmbient ⟨z, h⟩ else 0

noncomputable def valuationXPrime (i : Fin C.r) : ℝ := addValReal (C.toAmbient (C.monomialParam i))

def IsAdmissibleQuotient (z : E) : Prop :=
  ∃ f g : E, z = f / g ∧ D.IsHomogeneous f ∧ IsIntegral D.A f ∧ g ∈ D.A ∧ g ≠ 0 ∧ C.IsUnitMulMonomial g

structure IsChart : Prop where
  transcendenceBasis_mem : ∀ j, C.transcendenceBasis j ∈ C.κ
  transcendenceBasis_algebraicIndependent : AlgebraicIndependent k C.transcendenceBasis
  κ_fin : ∃ h : IntermediateField.adjoin k (Set.range C.transcendenceBasis) ≤ C.κ,
    FiniteDimensional (IntermediateField.adjoin k (Set.range C.transcendenceBasis)) (IntermediateField.extendScalars h)
  isHenselizationAtOrigin : IsHenselizationAtOrigin C.κ C.R C.vars
  trdeg_eq : Algebra.trdeg k D.K = C.r + D.numBoundary + C.c + C.d
  r_eq_finrank_divisibleValueGroup : C.r = Module.finrank ℚ (divisibleValueGroup D.residueField)
  residue_isAlgebraic : ∀ a ∈ D.residueField, ‖a‖ ≤ 1 → ∃ Q : Polynomial E, Q ≠ 0 ∧ (∀ i, Q.coeff i ∈ C.κ) ∧
    ‖Q.sum (fun i q => C.epsExtended q * a ^ i)‖ < 1
  A_subset_R : ∀ a : D.A, (a : E) ∈ C.R
  n_mem : ∀ i, D.n i ∈ C.R
  norm_toAmbient_le_one : ∀ z, ‖C.toAmbient z‖ ≤ 1
  not_isUnit_iff_norm_toAmbient_lt_one : ∀ z, ¬ IsUnit z ↔ ‖C.toAmbient z‖ < 1
  toAmbient_A : ∀ (a : D.A) (h : (a : E) ∈ C.R), C.toAmbient ⟨a, h⟩ = D.ρ a

def MonomialCondition : Prop :=
  (∀ j, C.x j ∈ D.K ∧ C.x j ≠ 0) ∧ 0 < C.chartRootOrder ∧
    (∀ i, ((C.monomialParam i : C.R) : E) ^ C.chartRootOrder = ∏ j, C.x j ^ C.monomialExponent i j) ∧
    (∀ i, C.toAmbient (C.monomialParam i) ≠ 0) ∧ (∀ i, C.valuationXPrime i ∈ divisibleValueGroup D.residueField) ∧ LinearIndependent ℤ C.valuationXPrime ∧
    (∀ γ ∈ D.positiveValues, ∃ c : Fin C.r → ℤ, (∀ i, 1 ≤ c i) ∧ γ = ∑ i, (c i : ℝ) * C.valuationXPrime i) ∧
    (∀ a ∈ D.monomials, C.IsUnitMulMonomial (a : E)) ∧
    (∀ a ∈ D.divisorEquations, ∃ g : C.R, (a : E) = (∏ i, ((C.monomialParam i : C.R) : E)) * g) ∧
    ∀ i, D.n i = ((C.boundaryParam i : C.R) : E) * C.laurentMonomial (C.boundaryExponent i)

def CoordinateConditionAt (p : Fin C.c) : Prop :=
  ((C.u p : C.R) : E) * C.laurentMonomial (C.radiusExponent p) = C.y p - C.center p ∧ D.IsHomogeneous (C.y p) ∧
    (C.center p = 0 ∨
      (C.y p ∈ D.K ∧ (∀ i, C.centerParam p i ∈ D.K) ∧ AlgebraicIndependent k (C.centerParam p) ∧ Irreducible (C.centerPoly p) ∧
        Polynomial.aeval (C.center p) (C.centerPoly p) = 0 ∧
        (∀ a' ∈ ((C.centerPoly p).map (algebraMap _ E)).roots, C.MemLocalizationAwayXPrime a') ∧
        C.IsUnitMulLaurentMonomial ((C.centerPoly p).map (algebraMap _ E)).leadingCoeff ∧
        ∀ a' ∈ ((C.centerPoly p).map (algebraMap _ E)).roots, ∀ a'' ∈ ((C.centerPoly p).map (algebraMap _ E)).roots, a' ≠ a'' →
          C.IsUnitMulLaurentMonomial (a' - a'') ∧
            ((a' - a'') / C.laurentMonomial (C.radiusExponent p) ∈ C.R ∨ C.laurentMonomial (C.radiusExponent p) / (a' - a'') ∈ C.R)))

def CoordinateCondition : Prop := ∀ p, C.CoordinateConditionAt p

def QuotientCondition : Prop :=
  (∀ j, C.IsAdmissibleQuotient (C.x j)) ∧ (∀ j, C.IsAdmissibleQuotient (C.transcendenceBasis j)) ∧ (∀ p, C.center p ≠ 0 → ∀ i, C.IsAdmissibleQuotient (C.centerParam p i)) ∧
    ∀ p, C.IsAdmissibleQuotient (C.y p)

def ContainsRootsOfUnity : Prop := D.rootOrder ∣ C.chartRootOrder ∧ ∃ ζ ∈ C.κ, IsPrimitiveRoot ζ C.chartRootOrder

def IsOfRationalType : Prop := C.IsChart ∧ C.MonomialCondition ∧ C.CoordinateCondition ∧ C.QuotientCondition ∧ C.ContainsRootsOfUnity

def IsFreeStronglyGood : Prop := IsFreeStronglyGoodAt D.K D.F C.R C.boundary

def epsKernel : Ideal C.R := RingHom.ker C.toAmbient.toRingHom

end RationalChart

end Chart

def RationalChartsExist (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValid n ρ → D.StandingConventions → ∃ C : RationalChart D, C.IsOfRationalType ∧ C.IsFreeStronglyGood

def RationalChartsExistAllRanks (n : ℕ) : Prop := ∀ ρ : ℕ, RationalChartsExist.{u} n ρ

def _root_.Foliation.Statement.RationalChartsExistAllDims : Prop := ∀ n : ℕ, RationalChartsExistAllRanks.{u} n

def RationalChartsExistAnyAmbient (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutDensity n ρ → D.StandingConventions → ∃ C : RationalChart D, C.IsOfRationalType ∧ C.IsFreeStronglyGood

def RationalChartsAmbientChange : Prop := ∀ n ρ : ℕ, RationalChartsExist.{u} n ρ → RationalChartsExistAnyAmbient.{u} n ρ

section REL

open Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

def IsNormalizedBlowupModel {K₀ : Type u} [Field K₀] [Algebra k K₀] (X : Model k K₀) (π : IdealSheaf k K₀) (W : Model k K₀) : Prop :=
  ∃ J : IdealSheaf k K₀, IsCoherentIdeal X J ∧ IsCosupportedIn X J π ∧ W = normalizedBlowup X J ∧
    ∀ R ∈ W, ∃ g : K₀, g ≠ 0 ∧ pullback X π R = spanIn R {g}

def IsFrame {K₀ : Type u} [Field K₀] [Algebra k K₀] (X : Model k K₀) (π : IdealSheaf k K₀) (W : Model k K₀)
    (β : IdealSheaf k K₀) : Prop :=
  IsNormalizedBlowupModel X π W ∧ IsNormalVariety W ∧ IsCoherentIdeal W β ∧ IsCosupportedIn W β (pullback X π) ∧ ∀ R ∈ W, radical R (β R) = β R

def _root_.Foliation.Statement.mapToExtension (K : IntermediateField k E) (S : Subalgebra k K) : Subalgebra k E := S.map K.val

def IsLinkedToModel (D : UniformizationData k Ω E) (W : Model k D.K) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K) : Prop :=
  IsAffineChart AK ∧ spec AK ⊆ W ∧ (∃ R₀ ∈ spec AK, w.HasCenter R₀) ∧ D.A = mapToExtension D.K AK ∧ D.localRing = mapToExtension D.K w.R ∧
    ∀ (a : D.A) (h : (a : E) ∈ D.K), ‖D.ρ a‖ = w.v ⟨a, h⟩

namespace RationalChart

variable {D : UniformizationData k Ω E} (C : RationalChart D)

def xPrimeE (i : Fin C.r) : E := ((C.monomialParam i : C.R) : E)
def sigmaE (i : Fin D.numBoundary) : E := ((C.boundaryParam i : C.R) : E)
def uE (p : Fin C.c) : E := ((C.u p : C.R) : E)

def rootSet : Set E := {z | ∃ p, C.center p ≠ 0 ∧ z ∈ ((C.centerPoly p).map (algebraMap _ E)).roots}

def chartGaloisExtension : IntermediateField D.K E :=
  IntermediateField.adjoin D.K
    ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range (fun i => ((C.monomialParam i : C.R) : E)) ∪ Set.range D.n ∪ C.rootSet)

def S : Subalgebra k E := C.R ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra

def maximalIdealSet : Set E := {z | ∃ h : z ∈ C.R, ¬ IsUnit (⟨z, h⟩ : C.R)}

def localizationAway (S' : Subalgebra k E) (Pset : Set E) : Subalgebra k E :=
  Algebra.adjoin k {z | ∃ a ∈ S', ∃ b ∈ S', b ∉ Pset ∧ z = a / b}

def polynomialLocalRing : Subalgebra k E :=
  localizationAway (Algebra.adjoin k ((IntermediateField.adjoin k (Set.range C.transcendenceBasis) : Set E) ∪
    Set.range (fun v => ((C.vars v : C.R) : E)))) C.maximalIdealSet

def kummerRadicands : Fin (C.r + D.numBoundary) → E :=
  Fin.append (fun i => ((C.monomialParam i : C.R) : E) ^ C.chartRootOrder) (fun i => ((C.boundaryParam i : C.R) : E) ^ C.chartRootOrder)

def kummerRoots : Fin (C.r + D.numBoundary) → E :=
  Fin.append (fun i => ((C.monomialParam i : C.R) : E)) (fun i => ((C.boundaryParam i : C.R) : E))

def adjoinKummerRoots : IntermediateField k E :=
  (IntermediateField.adjoin D.K ({z : E | z ^ C.chartRootOrder = 1} ∪ Set.range C.kummerRoots)).restrictScalars k

def Sn : Subalgebra k E := C.S ⊓ C.adjoinKummerRoots.toSubalgebra

end RationalChart

structure ChartConclusions (D : UniformizationData k Ω E) (C : RationalChart D) (W : Model k D.K) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K)
    (IsBlow : Model k D.K → Prop) : Prop where
  isGalois : FiniteDimensional D.K C.chartGaloisExtension ∧ IsGalois D.K C.chartGaloisExtension
  mem_fractions : ∀ z ∈ C.chartGaloisExtension, ∃ a ∈ C.R, ∃ b ∈ C.R, b ≠ 0 ∧ z = a / b
  action : ∀ τ : E ≃ₐ[D.K] E, (∀ j, τ (C.transcendenceBasis j) = C.transcendenceBasis j) ∧
    (∀ i, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ τ (C.xPrimeE i) = ζ * C.xPrimeE i) ∧
    (∀ i, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ τ (C.sigmaE i) = ζ * C.sigmaE i) ∧
    ∀ p, ∃ ζ : E, ζ ^ C.chartRootOrder = 1 ∧ (C.center p = 0 → τ (C.uE p) = ζ * C.uE p) ∧
      (C.center p ≠ 0 → τ (C.uE p) = ζ⁻¹ * (C.uE p + (C.center p - τ (C.center p)) / C.laurentMonomial (C.radiusExponent p)))
  S_eq : C.S = RationalChart.localizationAway ((integralClosure C.polynomialLocalRing E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra) C.maximalIdealSet
  S_essentiallyEtale : ∃ h : C.polynomialLocalRing ≤ C.S, @Algebra.EssentiallyEtale C.polynomialLocalRing C.S _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra
  S_isRegular : ∃ _ : IsRegularLocalRing C.S, ∃ y : Fin C.r ⊕ Fin D.numBoundary ⊕ Fin C.c → C.S,
    (∀ v, (y v : E) = ((C.vars v : C.R) : E)) ∧ Ideal.span (Set.range y) = maximalIdeal C.S
  R_indEtale : ∃ h : C.S ≤ C.R, @Algebra.LocalIndEtale C.S C.R _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra
  maximalIdeal_generated : ∀ z ∈ C.maximalIdealSet, ∃ (t : ℕ) (f : Fin t → E) (g : Fin t → E), (∀ i, f i ∈ C.S ∧ f i ∈ C.maximalIdealSet) ∧ (∀ i, g i ∈ C.R) ∧
    z = ∑ i, f i * g i
  blowup : ∃ W₁ : Model k D.K, IsBlow W₁ ∧ ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧
    ((mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) ∧
    ∃ JA : IdealSheaf k D.K, IsCoherentIdeal (spec AK) JA ∧ {R ∈ W₁ | ∃ R₀ ∈ spec AK, Dominates R R₀} = normalizedBlowup (spec AK) JA ∧

      (∀ R₀ ∈ spec AK, w.HasCenter R₀ → ∃ b : Fin C.r → ℕ, (∀ f ∈ JA R₀, ∃ g ∈ C.S, (f : E) = C.monomial b * g) ∧
        C.monomial b ∈ (Submodule.span C.S ((fun f : D.K => (f : E)) '' JA R₀) : Set E)) ∧
      ∀ h ∈ y₁, ∃ f ∈ AK, ∃ g ∈ AK, g ≠ 0 ∧ h = f / g ∧ C.IsUnitMulMonomial ((g : D.K) : E)
  inertia : ∀ τ : E ≃ₐ[D.K] E, (∀ z ∈ C.S, τ z ∈ C.S) →
    (∀ z ∈ C.S, τ z - z ∈ C.maximalIdealSet) → (∀ i, τ (C.xPrimeE i) = C.xPrimeE i) →
    (∀ i, τ (C.sigmaE i) = C.sigmaE i) → ∀ z ∈ C.chartGaloisExtension, τ z = z
  Sn_isWeakKummerData : ∀ y₁ : Subalgebra k D.K, w.HasCenter y₁ → ((mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) →
                     (∃ M : Ideal (kummerNormalization D.K (mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder), M.IsMaximal ∧ C.Sn = localizationAt (kummerNormalization D.K (mapToExtension D.K y₁) C.kummerRoots C.chartRootOrder) M) ∧
                     (∃ h : C.Sn ≤ C.S, @Algebra.EssentiallyEtale C.Sn C.S _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
                     (∃ _ : IsRegularLocalRing C.Sn, ∃ nb : Fin (C.r + D.numBoundary) → C.Sn, (∀ i, (nb i : E) = C.kummerRoots i) ∧
                       CodimOne.Local.Statement.IsPartOfRegularSystem nb) ∧
                     (∃ h : C.Sn ≤ C.R, @Algebra.LocalIndEtale C.Sn C.R _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra) ∧
                     IsWeakKummerData D.K (mapToExtension D.K y₁) C.kummerRadicands C.kummerRoots C.chartRootOrder

def RationalChart.FrameIdealInMonomialIdeal {D : UniformizationData k Ω E} (C : RationalChart D) (W : Model k D.K) (β : IdealSheaf k D.K) (w : SeminormPoint k D.K) : Prop :=
  ∀ R₀ ∈ W, w.HasCenter R₀ → ∀ f ∈ β R₀, ∃ g : C.R, (f : E) = (∏ i, C.xPrimeE i) * g

def _root_.Foliation.Statement.ChartConclusionsHoldWithFrame (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutGoodOrDensity n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType →
  ∀ (s : ℕ) (AX : Fin s → Subalgebra k D.K), CompleteModels.IsCompleteModel k AX → CompleteModels.IsSmoothModel k AX →
  ∀ π : IdealSheaf k D.K, IsCoherentIdeal (spaceOfAffineCharts AX) π →
  ∀ (W : Model k D.K) (β : IdealSheaf k D.K) (hF : IsFrame (spaceOfAffineCharts AX) π W β) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K),
    w ∈ (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).normalizedTubePoints → IsLinkedToModel D W AK w → C.FrameIdealInMonomialIdeal W β w →
    ChartConclusions D C W AK w (fun W₁ => (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).IsModel W₁)

def _root_.Foliation.Statement.ChartConclusionsHoldWithoutFrame (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValidWithoutGoodOrDensity n ρ → D.StandingConventions →
  ∀ C : RationalChart D, C.IsOfRationalType →
  ∀ (AK : Subalgebra k D.K) (w : SeminormPoint k D.K), IsLinkedToModel D (spec AK) AK w →
    ChartConclusions D C (spec AK) AK w (fun W₁ => ∃ J : IdealSheaf k D.K, IsCoherentIdeal (spec AK) J ∧ W₁ = normalizedBlowup (spec AK) J)

def _root_.Foliation.Statement.RelativeUniformizationOfDimAndRank (n ρ : ℕ) : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (D : UniformizationData k Ω E), D.IsValid n ρ →
  ∀ (s : ℕ) (AX : Fin s → Subalgebra k D.K), CompleteModels.IsCompleteModel k AX → CompleteModels.IsSmoothModel k AX →
  ∀ π : IdealSheaf k D.K, IsCoherentIdeal (spaceOfAffineCharts AX) π →
  ∀ (W : Model k D.K) (β : IdealSheaf k D.K) (hF : IsFrame (spaceOfAffineCharts AX) π W β) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K),
    w ∈ (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).normalizedTubePoints → IsLinkedToModel D W AK w →
  ∀ fπ : D.K, fπ ∈ AK → (∀ R ∈ spec AK, pullback (spaceOfAffineCharts AX) π R = spanIn R {fπ}) →
    IsStronglyVeryGood D.K D.F D.localRing D.G D.n D.rootOrder (fπ : E) →
  ∃ W₁ : Model k D.K, (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).IsModel W₁ ∧
  ∃ (Mon' : Finset D.A) (Pos' : Finset ℝ) (Div' : Finset D.A), D.monomials ⊆ Mon' ∧ D.positiveValues ⊆ Pos' ∧ D.divisorEquations ⊆ Div' ∧
    (D.withLists Mon' Pos' Div').IsValid n ρ ∧ (D.withLists Mon' Pos' Div').StandingConventions ∧
  ∃ C : RationalChart (D.withLists Mon' Pos' Div'), C.IsOfRationalType ∧ C.IsFreeStronglyGood ∧ ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧

    ((mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) ∧

    (∀ i, C.kummerRadicands i ∈ D.K) ∧
    (∃ fπ₁ ∈ y₁, pullback (spaceOfAffineCharts AX) π y₁ = spanIn y₁ {fπ₁} ∧
      IsStronglyVeryGood D.K D.F (mapToExtension D.K y₁) C.kummerRadicands C.kummerRoots C.chartRootOrder (fπ₁ : E)) ∧

    C.FrameIdealInMonomialIdeal W β w ∧

    ∀ h ∈ y₁, ∃ f ∈ AK, ∃ g ∈ AK, g ≠ 0 ∧ h = f / g ∧ C.IsUnitMulMonomial ((g : D.K) : E)

def RelativeUniformizationOfRationalCharts (n ρ : ℕ) : Prop := RationalChartsExist.{u} n ρ → RelativeUniformizationOfDimAndRank.{u} n ρ

def RelativeUniformization : Prop := ∀ n ρ : ℕ, RelativeUniformizationOfDimAndRank.{u} n ρ

end REL

end Foliation.Statement.RationalCharts
