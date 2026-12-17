import Foliation.Curves.GaloisCharts.PiecesGaloisChartsResolution
import Foliation.Curves.GaloisCharts.IncreasingDivisorialValuation
import Foliation.Curves.GaloisCharts.SaturationLogCanonicalAtRegular
import Foliation.Curves.GaloisCharts.ConjugateValuationExtensions

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels

def ChartDerivationNotIncreasingOverNonLcLocus : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m → 0 < m →
  ∀ (A : Subalgebra k K) (G l : K), IsDeltaEquationPiece k D AW AX m A G l →
  ∀ g : L, g ^ m = algebraMap K L G →
  ∀ δ : Derivation k L L, IsChartDerivation k D l g δ →
  ∀ μ : AddValuation L (WithTop ℤ), IsDivisorial k μ → (∀ a ∈ A, 0 ≤ μ (algebraMap K L a)) →
    (∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX →
      ValuationDominates (μ.comap (algebraMap K L)) (OX : Set K) → ¬ InLogCanonicalLocus k D OX) →
    OrderOfDerivationLE μ ⇑δ 1 0

def ChartDerivationGoodOverLcLocus : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m → (∀ j, Algebra.Smooth k (AX j)) →
  ∀ (A : Subalgebra k K) (G l : K), IsDeltaEquationPiece k D AW AX m A G l →
  ∀ (g ζ : L), IsGaloisChart k A m G g ζ (integralClosureIn k A L) → ∀ (hDt : (integralClosureIn k A L).FG),
  ∀ δ : Derivation k L L, IsChartDerivation k D l g δ →
  ∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt,
  ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → RingDominates (OX : Set K) (comapBaseField k K O : Set K) →
    InLogCanonicalLocus k D OX → IsLogCanonicalAt k O ⇑δ

def ExistsLogCanonicalSaturationCover : Prop :=
  ∀ (k L : Type u) [Field k] [CharZero k] [Field L] [Algebra k L] (E : Subalgebra k L),
    E.FG → HasFractionField k E → Algebra.Smooth k E →
  ∀ H : Subgroup (L ≃ₐ[k] L), Finite H → (∀ σ ∈ H, E.map σ.toAlgHom = E) →
  ∀ δ : Derivation k L L, δ ≠ 0 → (∀ a ∈ E, δ a ∈ E) →
    (∀ O : Subalgebra k L, (∃ P : Ideal E, P.IsMaximal ∧ (O : Set L) = localizationSet k E P) → IsLogCanonicalAt k O ⇑δ) →
  ∃ (n : ℕ) (h : Fin n → E), Ideal.span (Set.range h) = ⊤ ∧ (∀ r, h r ≠ 0) ∧
    (∀ r, ∀ σ ∈ H, σ (h r : L) = h r) ∧
    ∀ r, ∃ θ : Derivation k (awaySubalgebra k E (h r : L)) (awaySubalgebra k E (h r : L)),
      GeneratesSaturation δ θ ∧ ∀ p : Ideal (awaySubalgebra k E (h r : L)), p.IsMaximal → LogCanonicalAt θ p

def GaloisDescendedPieceProperties : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (B : Subalgebra k L),
    B.FG → HasFractionField k B → (∀ σ : L ≃ₐ[K] L, B.map (σ.restrictScalars k).toAlgHom = B) →
    (comapBaseField k K B).FG ∧ HasFractionField k (comapBaseField k K B) ∧
    ∀ Rr : Subalgebra k K, IsLocalRingOfPiece k (comapBaseField k K B) Rr ↔ ∃ O, IsLocalRingOfPiece k B O ∧ Rr = comapBaseField k K O

def DescendedResolutionComplete : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L]
    (A : Subalgebra k K), A.FG → HasFractionField k A → IsIntegrallyClosed A → ∀ (hDt : (integralClosureIn k A L).FG),
  ∀ V : ValuationSubring K, IsValuationRingOver k V → (A : Set K) ⊆ V →
    ∃ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, RingDominates (comapBaseField k K O : Set K) (V : Set K)

def DescendedResolutionSeparatedSameChart : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L]
    (A : Subalgebra k K), A.FG → HasFractionField k A → IsIntegrallyClosed A → ∀ (hDt : (integralClosureIn k A L).FG),
  ∀ O₁ ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, ∀ O₂ ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt,
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    RingDominates (comapBaseField k K O₁ : Set K) (V : Set K) → RingDominates (comapBaseField k K O₂ : Set K) (V : Set K) →
    comapBaseField k K O₁ = comapBaseField k K O₂

def DescendedResolutionSeparatedAcrossCharts : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L₁ L₂ : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    [Field L₁] [Algebra K L₁] [Algebra k L₁] [IsScalarTower k K L₁]
    [Field L₂] [Algebra K L₂] [Algebra k L₂] [IsScalarTower k K L₂] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m →
  ∀ (A₁ : Subalgebra k K) (G₁ l₁ : K), IsDeltaEquationPiece k D AW AX m A₁ G₁ l₁ →
  ∀ (g₁ ζ₁ : L₁), IsGaloisChart k A₁ m G₁ g₁ ζ₁ (integralClosureIn k A₁ L₁) → ∀ (h₁ : (integralClosureIn k A₁ L₁).FG),
  ∀ (A₂ : Subalgebra k K) (G₂ l₂ : K), IsDeltaEquationPiece k D AW AX m A₂ G₂ l₂ →
  ∀ (g₂ ζ₂ : L₂), IsGaloisChart k A₂ m G₂ g₂ ζ₂ (integralClosureIn k A₂ L₂) → ∀ (h₂ : (integralClosureIn k A₂ L₂).FG),
  ∀ O₁ ∈ resolutionLocalRings R k (integralClosureIn k A₁ L₁) h₁, ∀ O₂ ∈ resolutionLocalRings R k (integralClosureIn k A₂ L₂) h₂,
  ∀ V : ValuationSubring K, IsValuationRingOver k V →
    RingDominates (comapBaseField k K O₁ : Set K) (V : Set K) → RingDominates (comapBaseField k K O₂ : Set K) (V : Set K) →
    comapBaseField k K O₁ = comapBaseField k K O₂

def DescendedResolutionDominatesModel : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] {sW : ℕ} (AW : Fin sW → Subalgebra k K)
    (A : Subalgebra k K), A.FG → HasFractionField k A → IsIntegrallyClosed A →
    (∀ O, IsLocalRingOfPiece k A O → IsLocalRingOfModel k AW O) → ∀ (hDt : (integralClosureIn k A L).FG),
  ∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt,
    ∃ Rr : Subalgebra k K, IsLocalRingOfModel k AW Rr ∧ RingDominates (Rr : Set K) (comapBaseField k K O : Set K)

def DescendedResolutionIsoOverLcLocus : Prop :=
  ∀ (R : Hironaka.ResolutionRule.{u}), IsFunctorialEquivariantResolutionRule R →
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] (D : Derivation k K K), D ≠ 0 →
  ∀ (sX : ℕ) (AX : Fin sX → Subalgebra k K) (sW : ℕ) (AW : Fin sW → Subalgebra k K) (m : ℕ),
    IsPartialResolutionSetup k D AW AX m → (∀ j, Algebra.Smooth k (AX j)) →
  ∀ (A : Subalgebra k K) (G l : K), IsDeltaEquationPiece k D AW AX m A G l →
  ∀ (g ζ : L), IsGaloisChart k A m G g ζ (integralClosureIn k A L) → ∀ (hDt : (integralClosureIn k A L).FG),
    (∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX → InLogCanonicalLocus k D OX → IsLocalRingOfPiece k A OX →
      ∃ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, comapBaseField k K O = OX) ∧
    (∀ O ∈ resolutionLocalRings R k (integralClosureIn k A L) hDt, ∀ OX : Subalgebra k K, IsLocalRingOfModel k AX OX →
      InLogCanonicalLocus k D OX → RingDominates (OX : Set K) (comapBaseField k K O : Set K) → comapBaseField k K O = OX)

def ExistsAbelianEtaleQuotientChart : Prop :=
  ∀ (k K L : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
    [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L] (m : ℕ) (G : K) (g ζ : L),
    0 < m → G ≠ 0 → g ^ m = algebraMap K L G → IsPrimitiveRoot ζ m → IntermediateField.adjoin K {g, ζ} = ⊤ →
  ∀ B : Subalgebra k L, B.FG → HasFractionField k B → Algebra.Smooth k B → ζ ∈ B →
    (∀ σ : L ≃ₐ[K] L, B.map (σ.restrictScalars k).toAlgHom = B) →
  ∃ (Γ : Type u) (_ : CommGroup Γ) (_ : Finite Γ) (_ : MulSemiringAction Γ B) (_ : SMulCommClass Γ k B)
    (ψ : comapBaseField k K B →+* FixedPoints.subring B Γ),
    ψ.Etale ∧
    (∀ a : comapBaseField k K B, (((ψ a : FixedPoints.subring B Γ) : B) : L) = algebraMap K L (a : K)) ∧
    ∀ P : Ideal (comapBaseField k K B), P.IsPrime → ∃ Q : Ideal (FixedPoints.subring B Γ), Q.IsPrime ∧ Q.comap ψ = P

end Foliation.Curves.GaloisCharts
