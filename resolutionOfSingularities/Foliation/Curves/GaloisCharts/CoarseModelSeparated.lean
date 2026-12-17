import Foliation.Curves.GaloisCharts.GoodnessSaturationCoarseModel
import Foliation.Curves.GaloisCharts.ResolutionLocalRingsClauses

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

def ExistsDominatingValuationExtension : Prop :=
  ∀ (k K L : Type u) [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (B : Subalgebra k L),
    (∀ σ : L ≃ₐ[K] L, B.map (σ.restrictScalars k).toAlgHom = B) →
  ∀ (P : Ideal B), P.IsPrime → ∀ O : Subalgebra k L, (O : Set L) = localizationSet k B P →
  ∀ V : ValuationSubring K, RingDominates (comapBaseField k K O : Set K) (V : Set K) →
    ∃ W : ValuationSubring L, (∀ a : K, algebraMap K L a ∈ W ↔ a ∈ V) ∧
      RingDominates (O : Set L) (W : Set L)

def ExistsCommonCentreOnPieces : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m →
  ∀ (A₁ : Subalgebra k K) (G₁ l₁ : K), IsDeltaEquationPiece k D AW AX m A₁ G₁ l₁ →
  ∀ (A₂ : Subalgebra k K) (G₂ l₂ : K), IsDeltaEquationPiece k D AW AX m A₂ G₂ l₂ →
  ∀ V : ValuationSubring K, IsValuationRingOver k V → (A₁ : Set K) ⊆ V → (A₂ : Set K) ⊆ V →
    ∃ R₀ : Subalgebra k K, IsLocalRingOfPiece k A₁ R₀ ∧ IsLocalRingOfPiece k A₂ R₀ ∧
      RingDominates (R₀ : Set K) (V : Set K)

def LocalEquationRatioIsUnit : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m →
  ∀ (A₁ : Subalgebra k K) (G₁ l₁ : K), IsDeltaEquationPiece k D AW AX m A₁ G₁ l₁ →
  ∀ (A₂ : Subalgebra k K) (G₂ l₂ : K), IsDeltaEquationPiece k D AW AX m A₂ G₂ l₂ →
  ∀ R₀ : Subalgebra k K, IsLocalRingOfPiece k A₁ R₀ → IsLocalRingOfPiece k A₂ R₀ →
    G₂ / G₁ ∈ R₀ ∧ G₁ / G₂ ∈ R₀

def ExistsCommonBasicOpen : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (A₁ A₂ R₀ : Subalgebra k K),
    A₁.FG → HasFractionField k A₁ → IsIntegrallyClosed A₁ → A₂.FG → HasFractionField k A₂ → IsIntegrallyClosed A₂ →
    IsLocalRingOfPiece k A₁ R₀ → IsLocalRingOfPiece k A₂ R₀ →
  ∀ u : K, u ∈ R₀ → u ≠ 0 → u⁻¹ ∈ R₀ →
    ∃ (f₁ f₂ : K) (A₀ : Subalgebra k K), f₁ ∈ A₁ ∧ f₂ ∈ A₂ ∧ f₁ ≠ 0 ∧ f₂ ≠ 0 ∧ f₁⁻¹ ∈ R₀ ∧ f₂⁻¹ ∈ R₀ ∧
      awaySubalgebra k A₁ f₁ = A₀ ∧ awaySubalgebra k A₂ f₂ = A₀ ∧ u ∈ A₀ ∧ u⁻¹ ∈ A₀ ∧
      A₀.FG ∧ HasFractionField k A₀ ∧ IsIntegrallyClosed A₀

def LocalizationAwayIsEtale : Prop :=
  ∀ (k L : Type u) [Field k] [Field L] [Algebra k L] (Dd : Subalgebra k L), Dd.FG → HasFractionField k Dd →
  ∀ h : L, h ∈ Dd → h ≠ 0 →
    (awaySubalgebra k Dd h).FG ∧ HasFractionField k (awaySubalgebra k Dd h) ∧
    ∃ φ : Dd →ₐ[k] awaySubalgebra k Dd h, (∀ a : Dd, (φ a : L) = a) ∧ φ.toRingHom.Etale

def ExistsCommonEtaleChart : Prop :=
  ∀ (k K L₁ L₂ : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁]
    [Field L₂] [Algebra K L₂] [Algebra k L₂] [IsScalarTower k K L₂]
    (m : ℕ) (A₁ A₂ A₀ : Subalgebra k K) (G₁ G₂ f₁ f₂ : K),
    A₁.FG → HasFractionField k A₁ → IsIntegrallyClosed A₁ → A₂.FG → HasFractionField k A₂ → IsIntegrallyClosed A₂ →
    f₁ ∈ A₁ → f₁ ≠ 0 → f₂ ∈ A₂ → f₂ ≠ 0 → awaySubalgebra k A₁ f₁ = A₀ → awaySubalgebra k A₂ f₂ = A₀ →
    G₁ ≠ 0 → G₂ ≠ 0 → G₂ / G₁ ∈ A₀ → G₁ / G₂ ∈ A₀ →
  ∀ (g₁ ζ₁ : L₁), IsGaloisChart k A₁ m G₁ g₁ ζ₁ (integralClosureIn k A₁ L₁) →
  ∀ (g₂ ζ₂ : L₂), IsGaloisChart k A₂ m G₂ g₂ ζ₂ (integralClosureIn k A₂ L₂) →
  ∃ (L'' : Type u) (_ : Field L'') (_ : Algebra K L'') (_ : Algebra k L'') (_ : IsScalarTower k K L'')
    (_ : Algebra L₁ L'') (_ : IsScalarTower k L₁ L'') (_ : IsScalarTower K L₁ L'')
    (_ : Algebra L₂ L'') (_ : IsScalarTower k L₂ L'') (_ : IsScalarTower K L₂ L''),
    FiniteDimensional K L'' ∧ IsGalois K L'' ∧
    (∃ φ₁ : awaySubalgebra k (integralClosureIn k A₁ L₁) (algebraMap K L₁ f₁) →ₐ[k] integralClosureIn k A₀ L'',
      (∀ a, (φ₁ a : L'') = algebraMap L₁ L'' a) ∧ φ₁.toRingHom.Etale ∧
      ∀ Q : Ideal (awaySubalgebra k (integralClosureIn k A₁ L₁) (algebraMap K L₁ f₁)), Q.IsPrime →
        ∃ Q'' : Ideal (integralClosureIn k A₀ L''), Q''.IsPrime ∧ Q''.comap φ₁.toRingHom = Q) ∧
    (∃ φ₂ : awaySubalgebra k (integralClosureIn k A₂ L₂) (algebraMap K L₂ f₂) →ₐ[k] integralClosureIn k A₀ L'',
      (∀ a, (φ₂ a : L'') = algebraMap L₂ L'' a) ∧ φ₂.toRingHom.Etale ∧
      ∀ Q : Ideal (awaySubalgebra k (integralClosureIn k A₂ L₂) (algebraMap K L₂ f₂)), Q.IsPrime →
        ∃ Q'' : Ideal (integralClosureIn k A₀ L''), Q''.IsPrime ∧ Q''.comap φ₂.toRingHom = Q)

end Foliation.Curves.GaloisCharts
