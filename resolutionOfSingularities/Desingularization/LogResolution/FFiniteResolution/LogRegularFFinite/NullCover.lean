import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.NullPresentation
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

variable (k : Type u) [Field k]

def nullChartSubalgebra {e q : ℕ} (δ : Fin e → Derivation ℤ k k) (D M N₁ : ℕ) {K L : Type u} [Field K] [Algebra k K] [Field L]
    [Algebra k L] (i : K →ₐ[k] L) (θ : Fin q → K) (j ϖ : K) (lam : L) : Subalgebra k L :=
  Algebra.adjoin k ((i '' (Algebra.adjoin k (Set.range θ) : Set K)) ∪ {y | ∃ x ∈ jacobianMinors δ θ D, y = i x / i j} ∪
    {lam, lam / (i j ^ 2 * i ϖ ^ M), i ϖ ^ N₁ / lam})

def NullPresentationChart : Prop := (ringExpChar k).Prime → ∀ (K L : Type u) [Field K] [Algebra k K] [Field L] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (e q l D M N₁ : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k)
    (θ : Fin q → K) (g : Fin l → MvPolynomial (Fin q) k) (σv : Fin l ⊕ Fin D ≃ Fin q ⊕ Fin e) (ϖ : K) (lam : L),
  IsPBasisWithDualDerivations K s δ D → l + D = q + e → (∀ a, MvPolynomial.aeval θ (g a) = 0) →
  let v : Fin q ⊕ Fin e → K := Sum.elim θ (fun m => algebraMap k K (s m))
  let τ : Fin D → K := fun a => v (σv (Sum.inr a))
  let j : K := ((jacobianAt δ θ g).submatrix id (fun a => σv (Sum.inl a))).det
  j ≠ 0 → ϖ ∈ Algebra.adjoin k (Set.range θ) → ϖ ≠ 0 → 2 ≤ M → Transcendental K lam →
  IntermediateField.adjoin K {lam} = ⊤ → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart (Algebra.adjoin k (Set.range θ)) →
  ∃ p : LocalPresentation k L, p.T = lam ∧ (∀ a, p.ε a = false) ∧
    (∃ h : p.N = D, ∀ a, p.τ (algebraMap K L (τ a)) = C (algebraMap K L (τ a)) + C lam * X (Fin.cast h.symm a)) ∧
    p.IsGroupLaw ∧ p.IsAdaptedToChart (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ (IsScalarTower.toAlgHom k K L) θ j ϖ lam))

def NullCover {e : ℕ} (δ : Fin e → Derivation ℤ k k) (D M N₁ : ℕ) (B C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K)
    (F' : TorusVarietyWithBoundary k C.K C.j) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (q l : ι → ℕ) (θ : ∀ t, Fin (q t) → B.K) (g : ∀ t, Fin (l t) → MvPolynomial (Fin (q t)) k)
    (σv : ∀ t, Fin (l t) ⊕ Fin D ≃ Fin (q t) ⊕ Fin e) (ϖ : ι → B.K),
    (∀ t,
      let A : Subalgebra k B.K := Algebra.adjoin k (Set.range (θ t))
      let j : B.K := ((jacobianAt δ (θ t) (g t)).submatrix id (fun a => σv t (Sum.inl a))).det
      let O : Subalgebra k C.K := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i (θ t) j (ϖ t) lam)
      Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsAffineChart A ∧ spec A ⊆ B.space ∧ (∀ a, ∃ w, θ t a ∈ B.F.G.pc w) ∧ (∃ w, ϖ t ∈ B.F.G.pc w) ∧
      ϖ t ∈ A ∧ (∀ R' ∈ spec A, B.F.π R' = spanIn R' {ϖ t}) ∧
      (∀ a, MvPolynomial.aeval (θ t) (g t a) = 0) ∧ l t + D = q t + e ∧ j ≠ 0 ∧
      (∀ R ∈ spec O, pullback C.space (pullbackIdeal i B.space (jacobianIdeal δ D)) R = spanIn R {i j}) ∧ spec O ⊆ F'.X) ∧
    ∀ R ∈ F'.X, ∃ t, R ∈ spec (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.normalization (nullChartSubalgebra k δ D M N₁ i (θ t)
      (((jacobianAt δ (θ t) (g t)).submatrix id (fun a => σv t (Sum.inl a))).det) (ϖ t) lam))

def NullFamilyOfCover : Prop := ∀ (e : ℕ) (s : Fin e → k) (δ : Fin e → Derivation ℤ k k) (B : LocalizedFrame k) (D M M₀ N₁ : ℕ)
    (C : LocalizedFrame k) (i : B.K →ₐ[k] C.K) (lam : C.K) (sl : IdealSheaf k C.K) (F' : TorusVarietyWithBoundary k C.K C.j) (c' : PresentationChain F' F'.X)
    (hpp : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.BoundaryIdealPrincipal F'),
  IsPBasisWithDualDerivations B.K s δ D → ChainMovesConstantsByRadius B.c → (∀ R ∈ B.space, powIdeal B.boundaryIdeal M₀ R ⊆ jacobianIdeal δ D R) → M₀ + 2 ≤ M → 0 < N₁ →
  IsCubeOneVariable B C i lam N₁ → C.IsStable sl → Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IsLocalization C.F F' C.c c' sl →
  F'.X = {R ∈ normalizedBlowup C.space sl | lam ∈ pullback C.space (pullbackIdeal i B.space (mulIdeal (powIdeal (jacobianIdeal δ D) 2) (powIdeal B.F.π M))) R} →
  (∀ R ∈ F'.X, IsPrincipalAt (pullback C.space (pullbackIdeal i B.space (jacobianIdeal δ D))) R) → NullCover k δ D M N₁ B C i lam F' →
  ∃ (c'' : PresentationChain F' F'.X) (Nf : PresentationFamily F'.X), c''.tor = c'.tor ∧ c''.M = c'.M ++ [Nf] ∧
    (∀ l, IsNullPresentation (Nf.A l) (Nf.p l) lam ∧ HasPolynomialApproximation (Nf.p l) (Nf.A l)) ∧
    IsAdmissible k { K := C.K, j := C.j, F := F', c := c'', pp := hpp } lam ∧
    IsStrictlyStable c'' F'.X (pullback C.space (pullbackIdeal i B.space (jacobianIdeal (K := B.K) δ D))) ∧
    (∀ I : IdealSheaf k B.K, B.IsStable I → (∀ R ∈ B.space, powIdeal B.boundaryIdeal (M - 1) R ⊆ I R) →
      Nf.StrictlyStabilizesIdeal F'.X (pullback C.space (pullbackIdeal i B.space I))) ∧
    ∀ m, CodimensionBoundPredicate.HasCodimBound k B m → CodimensionBoundPredicate.HasCodimBound k { K := C.K, j := C.j, F := F', c := c'', pp := hpp } m

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes
