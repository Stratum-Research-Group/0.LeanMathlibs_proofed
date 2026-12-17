import Foliation.Curves.GlobalStep.GaloisQuotientBlowupStatement
import Foliation.Curves.GlobalStep.GradedVarietyFactsOverPerfectField
import Foliation.Curves.GlobalStep.IntegralClosureOfChart
import Foliation.Compat.Algebra.ChartSpectrumBasics

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Compat.Algebra GlobalStep

universe u

def integralClosureInField {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] (A : Subalgebra k K) : Set L :=
  {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ A) ∧ p.eval₂ (algebraMap K L) x = 0}

def ExistsGaloisStableBlowupThroughPoint : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (S : Subalgebra k L), IsLocalRing S → (∀ x : L, ∃ a ∈ S, ∃ b ∈ S, b ≠ 0 ∧ x = a / b) →
  ∀ (Co : Finset L) (r : ℕ) (x' : Fin r → L) (α : L → L) (s : L → K),
    (∀ c ∈ Co, c ∈ S) → (∀ i, x' i ∈ Co) →
    IsIntegrallyClosed S → At ≤ S →
    (let C : Set L := (Algebra.adjoin k (Co : Set L) : Set L)
     let P : Set L := {z | ∃ a ∈ C, ∃ b ∈ C, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}
     let Pint : Set L := {x | ∃ p : Polynomial L, p.Monic ∧ (∀ j, p.coeff j ∈ P) ∧ p.eval x = 0}
     (S : Set L) = {z | ∃ a ∈ Pint, ∃ b ∈ Pint, b ≠ 0 ∧ b ∉ nonUnits S ∧ z = a / b}) →
    (∀ c ∈ Co, α c ∈ At ∧ s c ∈ A ∧ s c ≠ 0 ∧ c = α c / algebraMap K L (s c) ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ algebraMap K L (s c) = u * ∏ i, x' i ^ e i) →
    (∀ σ : L ≃ₐ[K] L, ∀ c ∈ Co, σ c ∈ S ∨ (σ c ≠ 0 ∧ (σ c)⁻¹ ∈ S ∧
      ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ σ (α c) = u * ∏ i, x' i ^ e i)) →
  ∀ (Sβ : Set K), Sβ.Finite → Sβ ⊆ A →
    (∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c) →
  ∀ (vt : L → ℝ), vt 1 = 1 → (∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1) →
    (∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) →
    (∀ a ∈ nonUnits S, vt a < 1) → (∃ g ∈ Sβ, vt (algebraMap K L g) ≠ 0) →
  ∃ G : Set L, G.Finite ∧ G ⊆ At ∧ (∃ g ∈ G, g ≠ 0) ∧ (∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) ∧
    S ∈ normalizedBlowup (spec At) (fun R => spanIn R G) ∧
    (∃ M : ℕ, ∀ f : Fin M → K, (∀ i, f i ∈ spanIn A Sβ) →
      algebraMap K L (∏ i, f i) ∈ (Submodule.span At G : Set L)) ∧
    ∀ z ∈ S, ∃ x ∈ At, ∃ y ∈ At, vt y ≠ 0 ∧ z = x / y

def GaloisStableBlowupEqBaseIdealBlowup : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (G : Set L), G.Finite → G ⊆ At → (∃ g ∈ G, g ≠ 0) → (∀ σ : L ≃ₐ[K] L, ∀ x ∈ G, σ x ∈ G) →
  ∃ (SA : Set K) (n : ℕ), SA.Finite ∧ SA ⊆ A ∧ (∃ f ∈ SA, f ≠ 0) ∧
    normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) = normalizedBlowup (spec At) (fun R => spanIn R G) ∧
    ∀ f : Fin n → K, (∀ i, f i ∈ A ∧ algebraMap K L (f i) ∈ (Submodule.span At G : Set L)) →
      (∏ i, f i) ∈ spanIn A SA

def BlowupExtendedIdealGaloisDescent : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (SA : Set K), SA.Finite → SA ⊆ A → (∃ f ∈ SA, f ≠ 0) →
    (∀ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)),
      contraction (K := K) p ∈ normalizedBlowup (spec A) (fun R => spanIn R SA)) ∧
    (∀ R ∈ normalizedBlowup (spec A) (fun R => spanIn R SA),
      ∃ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)), R = contraction (K := K) p) ∧
    (∀ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)),
      ∀ p' ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)),
      contraction (K := K) p = contraction (K := K) p' → ∃ σ : L ≃ₐ[K] L, p' = p.map ((σ : L →ₐ[K] L).restrictScalars k))

def ContractionOfPointIsCentre : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K] (A : Subalgebra k K), IsAffineChart A →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L), (At : Set L) = integralClosureInField A →
  ∀ (w : SeminormPoint k K), (∃ R ∈ spec A, w.HasCenter R) →
  ∀ (S : Subalgebra k L), At ≤ S →
  ∀ (vt : L → ℝ), vt 1 = 1 → (∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1) →
    (∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) →
    (∀ a ∈ nonUnits S, vt a < 1) → (∀ a ∈ A, vt (algebraMap K L a) = w.v a) →
    (∀ z ∈ S, ∃ x ∈ At, ∃ y ∈ At, vt y ≠ 0 ∧ z = x / y) →
  w.HasCenter (contraction (K := K) S)

end Foliation.Curves.GlobalStep
