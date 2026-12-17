import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.TorusFamilies.TorificCharts
import Desingularization.LogResolution.FFiniteResolution.FrobeniusFinite.PrimeSubfield
open scoped BigOperators
open MvPowerSeries

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing

open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsGeneratedByPthPowersAndMonomials (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K)
    (W : Fin d → K) : Prop :=
  (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ ringExpChar K} ∪ {f | ∃ a ∈ Q, f = laurentMonomial e a} ∪
    Set.range y ∪ Set.range W)

def IsLogChartRing (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  Desingularization.LogRegularModels.IsAffineChart A ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧
  (monomialSubalgebra (k := k) e Q y W ≤ A ∧ IsGeneratedByPthPowersAndMonomials A e Q y W) ∧ HasPDegree (ringExpChar K) K (r + c + d) ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}

def IsLogTaylorMap {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) (T : K)
    (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) : Prop :=
  (∀ f, constantCoeff (τ f) = f) ∧
  (∀ i, τ (e i) = C (e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (y i) = C (y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (W i) = C (W i) + C T * X (Sum.inr (Sum.inr i)))

def IsLogTaylorShape {R : Subalgebra k K} {πR : Set K} (c : LogCoordinatesFFinite R πR) (T : K)
    (τ : K → MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) : Prop :=
  (∀ i, τ (c.e i) = C (c.e i : K) * (1 + C T * X (Sum.inl i))) ∧
  (∀ i, τ (c.y i) = C (c.y i) + C T * X (Sum.inr (Sum.inl i))) ∧
  (∀ i, τ (c.W i) = C (c.W i) + C T * X (Sum.inr (Sum.inr i)))

def logCoordinates {r c d : ℕ} (e : Fin r → Kˣ) (y : Fin c → K) (W : Fin d → K) : Fin r ⊕ Fin c ⊕ Fin d → K :=
  Sum.elim (fun i => (e i : K)) (Sum.elim y W)

end

section
variable (k : Type u) [Field k]

def LogCoordPBasisTaylorIntegral : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinatesFFinite R (π R),
  IsGeneratedByPthPowersAndMonomials R C.e C.Q C.y C.W ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (logCoordinates C.e C.y C.W) ∧
  ∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
    IsLogTaylorMap (k := k) C.e C.y C.W 1 τ → ∀ f ∈ R, CoeffsIn R (τ f)

def LogChartRingPBasisTaylorIntegral : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ → Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (logCoordinates e y W) ∧
  ∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K, IsLogTaylorMap (k := k) e y W 1 τ → ∀ f ∈ A, CoeffsIn A (τ f)

def TaylorMapExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinatesFFinite R (π R),
  (∀ T : K, ∃ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K, (∀ f, constantCoeff (τ f) = f) ∧
    IsLogTaylorShape C T τ ∧ (T ∈ R → ∀ f ∈ R, CoeffsIn R (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (C.e i) = τ' (C.e i)) → (∀ i, τ (C.y i) = τ' (C.y i)) →
    (∀ i, τ (C.W i) = τ' (C.W i)) → τ = τ'

def LogChartRingTaylorExistsUnique : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ →
  (∀ T : K, ∃ τ, IsLogTaylorMap (k := k) e y W T τ ∧ (T ∈ A → ∀ f ∈ A, CoeffsIn A (τ f))) ∧
  ∀ {σ : Type} [Finite σ] (τ τ' : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries σ K), (∀ f, constantCoeff (τ f) = f) →
    (∀ f, constantCoeff (τ' f) = f) → (∀ i, τ (e i) = τ' (e i)) → (∀ i, τ (y i) = τ' (y i)) →
    (∀ i, τ (W i) = τ' (W i)) → τ = τ'

def GoodPointHasLogChartRing : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A R : Subalgebra k K),
  Desingularization.LogRegularModels.IsAffineChart A → R ∈ Desingularization.LogRegularModels.spec A → (∃ S : Set K, S.Finite ∧ IsGeneratedOn A π S) → ∀ C : LogCoordinatesFFinite R (π R),
  ∃ s ∈ A, Desingularization.LogRegularModels.IsUnitIn R s ∧ ∃ a₀, IsLogChartRing π (away A s) C.e C.Q C.y C.W a₀

def LogChartRingPointsGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ → ∀ R ∈ Desingularization.LogRegularModels.spec A,
  ∃ (C : LogCoordinatesFFinite R (π R)) (φ : (Fin r → ℤ) →+ (Fin C.r → ℤ)), Function.Surjective φ ∧ C.Q = Q.map φ ∧
    (∀ a ∈ Q, φ a = 0 ↔ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a)) ∧ (∀ a, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a / laurentMonomial C.e (φ a))) ∧
    ∀ τ τ', IsLogTaylorMap (k := k) e y W 1 τ → IsLogTaylorMap (k := k) C.e C.y C.W 1 τ' →
      ∃ cc : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K,
        Desingularization.LogResolution.BirationalAlgebra.LogCharts.IsReparametrization R cc ∧ ∀ f, τ f = subst cc (τ' f)

def LogChartRingAdjoinSaturated : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q Q' : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ → Q ≤ Q' → Q'.FG → (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q' → a ∈ Q') →
  (∀ R ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})),
    Desingularization.LogRegularModels.radical R (π' R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}) →
  IsNormal (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) ∧
  IsLogChartRing π' (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})) e Q' y W a₀

def TaylorStableIdealIsMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : LogCoordinatesFFinite R (π R)) (τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K) (I : Set K),
  (∀ f, constantCoeff (τ f) = f) → IsLogTaylorShape C 1 τ → I ⊆ R → Desingularization.LogRegularModels.spanIn R I = I → (∀ f ∈ I, CoeffsIn I (τ f)) →
  I = Desingularization.LogRegularModels.spanIn R (I ∩ {m | ∃ a ∈ C.Q, m = laurentMonomial C.e a})

def ChartExistsPointOfFace : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q F : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ → F ≤ Q → (∀ a ∈ Q, ∀ b ∈ Q, a + b ∈ F → a ∈ F) → ∀ R ∈ Desingularization.LogRegularModels.spec A,
  (∀ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) → a ∈ F) → ∃ R' ∈ Desingularization.LogRegularModels.spec A, R ≤ R' ∧ ∀ a ∈ Q, (Desingularization.LogRegularModels.IsUnitIn R' (laurentMonomial e a) ↔ a ∈ F)

def FaceComplementSpanIsPrime : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : LogCoordinatesFFinite R (π R)) (F : AddSubmonoid (Fin C.r → ℤ)), F ≤ C.Q →
  (∀ a ∈ C.Q, ∀ b ∈ C.Q, a + b ∈ F → a ∈ F) →
  (1 : K) ∉ Desingularization.LogRegularModels.spanIn R {m | ∃ a ∈ C.Q, a ∉ F ∧ m = laurentMonomial C.e a} ∧
  ∀ x ∈ R, ∀ y ∈ R, x * y ∈ Desingularization.LogRegularModels.spanIn R {m | ∃ a ∈ C.Q, a ∉ F ∧ m = laurentMonomial C.e a} →
    x ∈ Desingularization.LogRegularModels.spanIn R {m | ∃ a ∈ C.Q, a ∉ F ∧ m = laurentMonomial C.e a} ∨ y ∈ Desingularization.LogRegularModels.spanIn R {m | ∃ a ∈ C.Q, a ∉ F ∧ m = laurentMonomial C.e a}

def LogCoordUnitMonomialExponentZero : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ (C : LogCoordinatesFFinite R (π R)) (a : Fin C.r → ℤ), Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial C.e a) → a = 0

def ChartUnitExponentMemFaceClosure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsLogChartRing π A e Q y W a₀ → ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ a : Fin r → ℤ, Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e a) →
  a ∈ AddSubgroup.closure {b | b ∈ Q ∧ Desingularization.LogRegularModels.IsUnitIn R (laurentMonomial e b)}

def MonomialIsUnitMulLogMonomial : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinatesFFinite R (π R), ∀ m ∈ Desingularization.LogRegularModels.monomials π R, ∃ a ∈ C.Q, Desingularization.LogRegularModels.IsUnitIn R (m / laurentMonomial C.e a)

def LogMonomialIsMonomialNonunitIff : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → π R ⊆ R → ∀ (C : LogCoordinatesFFinite R (π R)), ∀ a ∈ C.Q, laurentMonomial C.e a ∈ Desingularization.LogRegularModels.monomials π R ∧ (laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits R ↔ a ≠ 0)

def FreeCoordinatesEmptyOfMonomialRadical : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  IsPoint R → ∀ C : LogCoordinatesFFinite R (π R), Desingularization.LogRegularModels.nonUnits R ⊆ Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.nonUnits R ∩ Desingularization.LogRegularModels.monomials π R) → C.c = 0

def SncIffRegularMonomialBoundary : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R],
  IsPoint R → (IsStrictNormalCrossingsFFinite π R ↔ IsRegularLocalRing R ∧ ∃ (m : ℕ) (z : Fin m → R) (S : Finset (Fin m)),
    Ideal.span (Set.range z) = IsLocalRing.maximalIdeal R ∧ ringKrullDim R = m ∧
    Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {((∏ i ∈ S, z i : R) : K)})

def RegularPointIsGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (W : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K),
  Desingularization.LogRegularModels.IsNormalVariety W → ∀ R ∈ W, IsRegularLocalRing R → (1 : K) ∈ π R → IsLogRegularFFinite π R

end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsCharacter (k : Type u) [Field k] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) {d : ℕ}
    (_W : Fin d → K) : Prop :=
  χ 0 = 1 ∧ ∀ x y, χ (x + y) = χ x * χ y

def IsGeneratedOverPthPowers (S : Set K) (A : Subalgebra k K) : Prop :=
  (A : Set K) ⊆ Subring.closure ({x | ∃ a ∈ A, x = a ^ ringExpChar K} ∪ S)

open Desingularization.LogResolution.Torification in
structure HomogeneousLogCoordinates (i : K →ₐ[k] K') (μ : K') (M : ℕ) (g : K) (R' : Subalgebra k K') where
  (r c d : ℕ)
  Q : AddSubmonoid (Fin r → ℤ)
  a₀ : Fin r → ℤ
  wt : ExponentLattice r c →+ ℤ
  q : ℤ
  m₁ : ExponentLattice r c
  χ : ExponentLattice r c → K'
  W : Fin d → K
  fg : Q.FG
  sat : IsSaturated Q
  gen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤
  a0_mem : a₀ ∈ Q
  unit : ∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q
  hq : q * wt (0, 0, 1) = M
  hm : m₁ ∈ extendedMonoid Q c ∧ m₁.2.1 = 0 ∧ wt m₁ = 1
  char : IsCharacter k χ fun l => i (W l)
  hwt : ∀ x, HasPowerWeight i μ (wt x) (χ x)
  mem : ∀ x ∈ extendedMonoid Q c, χ x ∈ R'
  nonU : ∀ x ∈ extendedMonoid Q c, wt x = 0 → x ≠ 0 → ¬ Desingularization.LogRegularModels.IsUnitIn R' (χ x)
  span : ∀ l, ∀ f ∈ R', HasPowerWeight i μ l f → f ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) {h | ∃ x ∈ extendedMonoid Q c, wt x = l ∧ h = χ x}
  maxl : ∀ f ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i), i f ∈ Desingularization.LogRegularModels.spanIn ((R'.comap i).map i) {h | ∃ x ∈ extendedMonoid Q c, wt x = 0 ∧ x ≠ 0 ∧ h = χ x}
  res : IsResidueFieldPBasis (ringExpChar K) (R'.comap i) W
  dim : HasPDegree (ringExpChar K) K (r + c + d)
  bdry : Desingularization.LogRegularModels.radical R' {i g} = Desingularization.LogRegularModels.radical R' {χ (a₀, 0, 0)}

end

section
variable (k : Type u) [Field k]
open Desingularization.LogResolution.Torification Desingularization.LogResolution.FrameTowers

def SplitMonoidChartGood : Prop := ∀ {K : Type u} [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] (χ : Λ → K) (Q' : Set Λ)
    (a₀ : Λ) {d : ℕ} (W : Fin d → K) (A : Subalgebra k K), IsCharacter k χ W → IsSplitWithOrderUnit Q' a₀ → A.FG → GeneratesField A →
  (monoidSubalgebra k χ Q' W ≤ A ∧ IsGeneratedOverPthPowers (χ '' Q' ∪ Set.range W) A ∧ HasPDegree (ringExpChar K) K (Module.finrank ℤ Λ + d)) →
  Desingularization.LogRegularModels.IsAffineChart A ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, ∀ π : Desingularization.LogRegularModels.IdealSheaf k K, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {χ a₀} → IsLogRegularFFinite π R

def HomogeneousLogCoordinatesExist : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), TorificationSetting i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, IsLogRegularFFinite (principalIdeal (i g)) R' →
  Nonempty (HomogeneousLogCoordinates i μ M g R')

def InvariantPartIsLogChart : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), TorificationSetting i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, ∀ D : HomogeneousLogCoordinates i μ M g R',
  ∃ (A₀ : Subalgebra k K) (χ₀ : D.wt.ker → K), (∀ x, i (χ₀ x) = D.χ x) ∧ Desingularization.LogRegularModels.IsAffineChart A₀ ∧ R'.comap i ∈ Desingularization.LogRegularModels.spec A₀ ∧
    (monoidSubalgebra k χ₀ {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} D.W ≤ A₀ ∧
      IsGeneratedOverPthPowers (χ₀ '' {x | (x : ExponentLattice D.r D.c) ∈ extendedMonoid D.Q D.c} ∪ Set.range D.W) A₀) ∧
    R' ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k (i '' (A₀ : Set K) ∪ D.χ '' extendedMonoid D.Q D.c))

def TorusBlowupGood : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (μ : K')
    (E : Subalgebra k K') (M : ℕ) (c g : K), TorificationSetting i μ E M c g → ∀ R' ∈ Desingularization.LogRegularModels.spec E, IsLogRegularFFinite (principalIdeal (i g)) R' →
  ∀ R'' ∈ Desingularization.LogRegularModels.normalizedBlowup {R'} (torificIdeal i μ M), IsLogRegularFFinite (principalIdeal (i g)) R'' ∧ IsLogRegularFFinite (principalIdeal g) (R''.comap i)

def HomogeneousLogChartOfHomogeneousGenerators : Prop := ∀ (K : Type u) [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j) (π : Desingularization.LogRegularModels.IdealSheaf k K)
  (A R : Subalgebra k K), Desingularization.LogRegularModels.IsAffineChart A → G.IsInvariant A → R ∈ Desingularization.LogRegularModels.spec A →
  (∃ S : Set K, S.Finite ∧ (∀ f ∈ S, Desingularization.LogResolution.BirationalAlgebra.IsHomogeneous G f) ∧ IsGeneratedOn A π S) →
  ∀ C : LogCoordinatesFFinite R (π R), (∀ i, Desingularization.LogResolution.BirationalAlgebra.IsHomogeneous G (C.e i : K)) → (∀ i, Desingularization.LogResolution.BirationalAlgebra.IsHomogeneous G (C.y i)) → (∀ i, Desingularization.LogResolution.BirationalAlgebra.IsHomogeneous G (C.W i)) →
  ∃ s ∈ A, Desingularization.LogResolution.BirationalAlgebra.IsHomogeneous G s ∧ Desingularization.LogRegularModels.IsUnitIn R s ∧ ∃ a₀, IsLogChartRing π (away A s) C.e C.Q C.y C.W a₀

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsWeakLogChartRing (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) {r c d : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ) : Prop :=
  (A.FG ∧ GeneratesField A) ∧ Q.FG ∧ (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) ∧
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ ∧
  (monomialSubalgebra (k := k) e Q y W ≤ A ∧ IsGeneratedByPthPowersAndMonomials A e Q y W) ∧ HasPDegree (ringExpChar K) K (r + c + d) ∧
  a₀ ∈ Q ∧ (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.radical R (π R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀}

end

section
variable (k : Type u) [Field k]

def WeakLogChartRingPointsGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  IsWeakLogChartRing π A e Q y W a₀ → ∀ R ∈ Desingularization.LogRegularModels.spec A, IsLogRegularFFinite π R

def GoodPointIsNormalOfFG : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (A R : Subalgebra k K),
  A.FG → GeneratesField A → R ∈ Desingularization.LogRegularModels.spec A → IsLogRegularFFinite π R → IsNormal R

def LogCoordPBasisTaylorIntegralOfFG : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) (R : Subalgebra k K),
  (∃ A : Subalgebra k K, A.FG ∧ GeneratesField A ∧ R ∈ Desingularization.LogRegularModels.spec A) → ∀ C : LogCoordinatesFFinite R (π R),
  IsGeneratedByPthPowersAndMonomials R C.e C.Q C.y C.W ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (logCoordinates C.e C.y C.W) ∧
  ∀ τ : K →ₐ[Desingularization.LogResolution.primeSubfield k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
    IsLogTaylorMap (k := k) C.e C.y C.W 1 τ → ∀ f ∈ R, CoeffsIn R (τ f)

end

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing
