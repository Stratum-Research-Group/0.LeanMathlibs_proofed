import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
universe u

namespace Desingularization.FunctorialResolution.GroupoidQuotient

open Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

abbrev GeneralLinearVariables (r : ℕ) : Type := (Fin r × Fin r) ⊕ (Fin r × Fin r) ⊕ Fin 4

def representationEval {k : Type u} [Field k] {r L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    {D : Type u} [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ) : Matrix (Fin L) (Fin L) D :=
  ρ.map (MvPolynomial.aeval (Sum.elim (fun ij => (g₀ : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
    (Sum.elim (fun ij => ((g₀⁻¹ : GL (Fin r) D) : Matrix (Fin r) (Fin r) D) ij.1 ij.2)
      (fun i : Fin 4 => if i = 0 then (u : D) else if i = 1 then ((u⁻¹ : Dˣ) : D)
        else if i = 2 then (v : D) else ((v⁻¹ : Dˣ) : D)))))

def IsRepresentation {k : Type u} [Field k] {r L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k)) : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra k D],
    (∀ (g₀ g₁ : GL (Fin r) D) (u u' v v' : Dˣ),
      representationEval ρ (g₀ * g₁) (u * u') (v * v') = representationEval ρ g₀ u v * representationEval ρ g₁ u' v') ∧
    (∀ v : Dˣ, representationEval ρ 1 1 v = (v : D) • (1 : Matrix (Fin L) (Fin L) D)) ∧
    (∀ (g₀ : GL (Fin r) D) (u v : Dˣ), (g₀ : Matrix (Fin r) (Fin r) D).IsDiag → (representationEval ρ g₀ u v).IsDiag)

def invariantEval {k R : Type u} [Field k] [CommRing R] [Algebra k R] {r L : ℕ}
    (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ) {D : Type u} [CommRing D] [Algebra k D]
    (σ : R →ₐ[k] D) (g : GL (Fin r) D) : Fin L → D :=
  fun i => (((Matrix.GeneralLinearGroup.det g)⁻¹ : Dˣ) : D) ^ N *
    MvPolynomial.eval₂ σ.toRingHom (fun ij => (g : Matrix (Fin r) (Fin r) D) ij.1 ij.2) (κ i)

def PointOfIdeals {k : Type u} [Field k] {L : ℕ} (IB aB : Ideal (MvPolynomial (Fin L) k)) {D : Type u} [CommRing D]
    [Algebra k D] (b : Fin L → D) : Prop :=
  (∀ a ∈ IB, MvPolynomial.aeval b a = 0) ∧ Ideal.map (MvPolynomial.aeval b).toRingHom aB = ⊤

def ActionCommutes (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (e' : Fin r → ℕ)
    (I : Ideal (FrameGroupoidRing k R r)) : Prop :=
  ∀ (D : Type u) [CommRing D] (u : Dˣ) (x y : FrameGroupoidRing k R r →+* D), IsPointOf (separablePart k R r I) x →
    pointSource y = pointSource x → pointTarget y = pointTarget x →
    pointMatrix y = Matrix.diagonal (fun i => (u : D) ^ e' i) * pointMatrix x * Matrix.diagonal (fun i => ((u⁻¹ : Dˣ) : D) ^ e' i) →
    IsPointOf (separablePart k R r I) y

abbrev MatrixCoordinateLocalization (R : Type u) [CommRing R] (r : ℕ) (f : R) : Type u :=
  Localization.Away ((MvPolynomial.X none : MvPolynomial (Option (Fin r × Fin r)) R) *
    (Matrix.of fun i j : Fin r => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det *
    MvPolynomial.C f)

def orbitCoordinateValue {R : Type u} [CommRing R] {r L : ℕ} (f : R) (κ : Fin L → MvPolynomial (Fin r × Fin r) R) (N : ℕ)
    (i : Fin L) : MatrixCoordinateLocalization R r f :=
  algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f)
      (MvPolynomial.X none * MvPolynomial.rename some (κ i)) *
    (algebraMap (MvPolynomial (Option (Fin r × Fin r)) R) (MatrixCoordinateLocalization R r f) (MvPolynomial.X none * MvPolynomial.C f) *
      IsLocalization.Away.invSelf ((MvPolynomial.X none : MvPolynomial (Option (Fin r × Fin r)) R) *
        (Matrix.of fun i j : Fin r => (MvPolynomial.X (some (i, j)) : MvPolynomial (Option (Fin r × Fin r)) R)).det *
        MvPolynomial.C f)) ^ N

def QuotientConditions (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R] (r : ℕ) (e' : Fin r → ℕ)
    (I : Ideal (FrameGroupoidRing k R r)) (f₀ f : R) (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin r × Fin r) R)
    (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f) : Prop :=
  f ≠ 0 ∧ f₀ ∣ f ∧ IsRepresentation ρ ∧
  (∀ i, c1 (MvPolynomial.X i) = orbitCoordinateValue f κ N i) ∧
  (∀ h ∈ aB, Algebra.Smooth k (Localization.Away (Ideal.Quotient.mk IB h))) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (b : Fin L → D) (g₀ : GL (Fin r) D) (u v : Dˣ),
    PointOfIdeals IB aB b → PointOfIdeals IB aB ((representationEval ρ g₀ u v).mulVec b)) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g : GL (Fin r) D) (l : Dˣ),
    IsUnit (σ f) → PointOfIdeals IB aB (fun i => (l : D) * invariantEval κ N σ g i)) ∧
  (∃ hker : ∀ a ∈ IB, c1 a = 0, ∀ h ∈ aB,
    (Localization.awayMap (Ideal.Quotient.lift IB c1.toRingHom hker) (Ideal.Quotient.mk IB h)).Smooth) ∧
  (∀ P : PrimeSpectrum (MvPolynomial (Fin L) k), IB ≤ P.asIdeal → ¬ aB ≤ P.asIdeal →
    ∃ Q : PrimeSpectrum (MatrixCoordinateLocalization R r f), PrimeSpectrum.comap c1.toRingHom Q = P) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D) (l l' : Dˣ),
    IsUnit (σ f) → IsUnit (σ' f) →
    (fun i => (l : D) * invariantEval κ N σ g i) = (fun i => (l' : D) * invariantEval κ N σ' g' i) →
    ∃ x : FrameGroupoidRing k R r →ₐ[k] D, IsPointOf (separablePart k R r I) x.toRingHom ∧ pointSource x.toRingHom = σ.toRingHom ∧
      pointTarget x.toRingHom = σ'.toRingHom ∧ pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D)) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (σ σ' : R →ₐ[k] D) (g g' : GL (Fin r) D)
    (x : FrameGroupoidRing k R r →ₐ[k] D), IsUnit (σ f) → IsUnit (σ' f) → IsPointOf (separablePart k R r I) x.toRingHom →
    pointSource x.toRingHom = σ.toRingHom → pointTarget x.toRingHom = σ'.toRingHom →
    pointMatrix x.toRingHom = ((g' * g⁻¹ : GL (Fin r) D) : Matrix _ _ D) →
    ∃ lam : Dˣ, invariantEval κ N σ' g' = fun i => (lam : D) * invariantEval κ N σ g i) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g₀ : GL (Fin r) D), IsUnit (σ f) →
    invariantEval κ N σ (g * g₀⁻¹) = (representationEval ρ g₀ 1 1).mulVec (invariantEval κ N σ g)) ∧
  (∀ (D : Type u) [CommRing D] [Algebra k D] (σ : R →ₐ[k] D) (g g' : GL (Fin r) D) (u : Dˣ), IsUnit (σ f) →
    (g' : Matrix (Fin r) (Fin r) D) = Matrix.diagonal (fun i => (u : D) ^ e' i) * g →
    invariantEval κ N σ g' = fun i => ((u ^ n₀ : Dˣ) : D) * (representationEval ρ 1 u 1).mulVec (invariantEval κ N σ g) i)

def GroupQuotientExists : Prop :=
  ∀ (k R : Type u) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.Smooth k R] (r : ℕ) (e e' : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R),
    f₀ ≠ 0 → (sourceAway k R r I f₀).Smooth → (targetAway k R r I f₀).Smooth → IsSubgroupoidAway k R r f₀ (separablePart k R r I) →
    ContainsWeightedTorus k R r e (separablePart k R r I) → ActionCommutes k R r e' I →
    ∃ (f : R) (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
      (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin r × Fin r) R)
      (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f),
      QuotientConditions k R r e' I f₀ f L N n₀ ρ IB aB κ c1

def IsStablePair {k : Type u} [Field k] {r L : ℕ} (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
    (IB aB : Ideal (MvPolynomial (Fin L) k)) : Prop :=
  ∀ (D : Type u) [CommRing D] [Algebra k D] (g₀ : GL (Fin r) D) (u v : Dˣ),
    let sub : MvPolynomial (Fin L) k →ₐ[k] MvPolynomial (Fin L) D :=
      MvPolynomial.aeval (fun i => ∑ j, MvPolynomial.C ((representationEval ρ g₀ u v) i j) * MvPolynomial.X j)
    (∀ f ∈ IB, sub f ∈ Ideal.map (MvPolynomial.map (algebraMap k D)) IB) ∧
    (∀ f ∈ aB, sub f ∈ Ideal.map (MvPolynomial.map (algebraMap k D)) aB)

def StableGroupQuotient : Prop :=
  ∀ (k R : Type u) [Field k] [PerfectField k] [CommRing R] [IsDomain R] [Algebra k R] [Algebra.FiniteType k R]
    [Algebra.Smooth k R] (r : ℕ) (e e' : Fin r → ℕ) (I : Ideal (FrameGroupoidRing k R r)) (f₀ : R),
    f₀ ≠ 0 → (sourceAway k R r I f₀).Smooth → (targetAway k R r I f₀).Smooth → IsSubgroupoidAway k R r f₀ (separablePart k R r I) →
    ContainsWeightedTorus k R r e (separablePart k R r I) → ActionCommutes k R r e' I →
    ∃ (f : R) (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables r) k))
      (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin r × Fin r) R)
      (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R r f),
      QuotientConditions k R r e' I f₀ f L N n₀ ρ IB aB κ c1 ∧ IsStablePair ρ IB aB

end

end Desingularization.FunctorialResolution.GroupoidQuotient
