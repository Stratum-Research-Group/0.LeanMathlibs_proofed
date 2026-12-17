import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.CodimensionBound
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogRegularFFinite
import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.TaylorCoeffJacobian
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PolydiscInvariance
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def jacobianMinors {q e : ℕ} (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (D : ℕ) : Set K :=
  {x | ∃ (g : Fin (q + e - D) → MvPolynomial (Fin q) k) (C : Fin (q + e - D) → Fin q ⊕ Fin e),
    (∀ i, MvPolynomial.aeval θ (g i) = 0) ∧ Function.Injective C ∧
    x = ((jacobianAt δ θ g).submatrix id C).det}

def jacobianIdeal {e : ℕ} (δ : Fin e → Derivation ℤ k k) (D : ℕ) : IdealSheaf k K := fun R =>
  spanIn R {x | ∃ (q : ℕ) (θ : Fin q → K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) ∧
    R ∈ spec (Algebra.adjoin k (Set.range θ)) ∧ x ∈ jacobianMinors δ θ D}

structure IsPBasisWithDualDerivations (K : Type u) [Field K] [Algebra k K] {e : ℕ} (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ) : Prop where
  basis : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar k) s
  deriv : ∀ m m', δ m (s m') = if m = m' then 1 else 0
  pdeg : HasPDegree (ringExpChar K) K D

def HasPolynomialApproximation (p : LocalPresentation k K) (A : Subalgebra k K) : Prop :=
  p.T ∈ A ∧ ∀ f ∈ A, ∀ n : ℕ, ∃ h P : MvPolynomial (Fin p.N) K,
    (∀ β, h.coeff β ∈ A) ∧ (∀ β, P.coeff β ∈ A) ∧ MvPolynomial.constantCoeff h = 1 ∧
    ∀ β, coeff β ((h : MvPowerSeries (Fin p.N) K) * p.τ f - (P : MvPowerSeries (Fin p.N) K)) ∈ powMulSet A p.T n

structure IsNullPresentation (A : Subalgebra k K) (p : LocalPresentation k K) (lam : K) : Prop where
  T_eq : p.T = lam
  eps : ∀ i, p.ε i = false
  basis : ∃ τ : Fin p.N → K, (∀ i, τ i ∈ A) ∧
    Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) (Fin.snoc τ lam : Fin (p.N + 1) → K) ∧
    ∀ i, p.τ (τ i) = C (τ i) + C lam * X i

def HasNullFamily {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (lam : K) : Prop :=
  ∃ m ∈ c.M, ∀ i, IsNullPresentation (m.A i) (m.p i) lam ∧ HasPolynomialApproximation (m.p i) (m.A i)

def ScalesOnChartRings {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (c : PresentationChain F V) (lam : K) : Prop :=
  ∀ m ∈ c.M, ∀ i, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.IsUnitMultiple (m.A i : Set K) (m.p i).τ lam
end

variable (k : Type u) [Field k]

structure IsAdmissible (A : LocalizedFrame k) (lam : A.K) : Prop where
  hChainMovesConstants : ChainMovesConstantsByRadius A.c
  null : HasNullFamily A.c lam
  scales : ScalesOnChartRings A.c lam
  mono : ∀ R ∈ A.space, lam ∈ monomials A.boundaryIdeal R

def JacobianCriterionRegular : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ (q : ℕ) (θ : Fin q → K), Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) →
  ∀ R ∈ spec (Algebra.adjoin k (Set.range θ)), (∃ x ∈ jacobianMinors δ θ D, IsUnitIn R x) ↔ IsRegularLocalRing R

def PowUniformizerLeJacobianIdeal : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ {j : ℕ} (F : TorusVarietyWithBoundary k K j), ∃ M₀ : ℕ, ∀ R ∈ F.X, powIdeal F.π M₀ R ⊆ jacobianIdeal δ D R

def JacobianIdealStrictlyStable : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ {j : ℕ} (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X), IsStrictlyStable c F.X (jacobianIdeal δ D)

def JacobianIdealMonomialAtGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (D : ℕ), IsPBasisWithDualDerivations K s δ D → ∀ {j : ℕ} (F : TorusVarietyWithBoundary k K j), ∀ R ∈ F.X, IsLogRegular F.π R → IsMonomialIdeal F.π (jacobianIdeal δ D) R

def PBasisAndCoeffBoundOfMinorNeZero : Prop := (ringExpChar k).Prime → ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra K L] (e q l D : ℕ) (s : Fin e → k)
    (δ : Fin e → Derivation ℤ k k) (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k)
    (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (lam : L) (O : Subring L) (N : L →+* MvPowerSeries (Fin D) L),
  IsPBasisWithDualDerivations K s δ D → l + D = q + e → (∀ i, MvPolynomial.aeval θ (g i) = 0) →
  Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) →
  let v : Fin q ⊕ Fin e → K := Sum.elim θ (fun m => algebraMap k K (s m))
  let τ : Fin D → K := fun i => v (σv (Sum.inr i))
  let j : K := ((jacobianAt δ θ g).submatrix id (fun i => σv (Sum.inl i))).det
  j ≠ 0 →
  (∀ a ∈ Algebra.adjoin k (Set.range θ), algebraMap K L a ∈ O) → lam ∈ O → lam / algebraMap K L j ∈ O →
  (∀ C' : Fin l → Fin q ⊕ Fin e, Function.Injective C' →
    algebraMap K L ((jacobianAt δ θ g).submatrix id C').det / algebraMap K L j ∈ O) →
  (∀ f, constantCoeff (N f) = f) → (∀ i, N (algebraMap K L (τ i)) = C (algebraMap K L (τ i)) + C lam * X i) →
  N lam = C lam →
  Desingularization.LogResolution.ThickLocalUniformization.IsPBasis (ringExpChar K) τ ∧
    ∀ f ∈ Algebra.adjoin k (Set.range θ), ∀ β : Fin D →₀ ℕ, β ≠ 0 →
      ∃ o ∈ O, coeff β (N (algebraMap K L f)) = lam * (lam / algebraMap K L j) ^ (β.degree - 1) * o

def GaussPointSupportEqTop : Prop := ∀ (A : LocalizedFrame k) (lam : A.K), IsAdmissible k A lam → ∀ w ∈ A.F.tube A.space,
  ∀ η, A.c.IsGaussPoint w η → η.R = ⊤

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
