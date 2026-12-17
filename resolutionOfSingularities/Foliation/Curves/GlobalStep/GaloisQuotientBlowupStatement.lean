import Foliation.Curves.GlobalStep.VeryGoodPointStatements

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def contraction {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (S : Subalgebra k L) :
    Subalgebra k K :=
  S.comap (IsScalarTower.toAlgHom k K L)

def ExistsGaloisStableBlowupOverChart : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (W : Model k K) (hW : IsNormalVariety W) (β : IdealSheaf k K) (hβ : IsCoherentIdeal W β),
  ∀ w ∈ (GradedVarietyWithBoundary.ofVariety W hW β hβ).normalizedTubePoints,
  ∀ (A : Subalgebra k K), IsAffineChart A → spec A ⊆ W → (∃ R ∈ spec A, w.HasCenter R) →
  ∀ (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] [FiniteDimensional K L] [IsGalois K L],
  ∀ (At : Subalgebra k L),
    (At : Set L) = {x | ∃ p : Polynomial K, p.Monic ∧ (∀ j, p.coeff j ∈ A) ∧ p.eval₂ (algebraMap K L) x = 0} →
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

    (∀ f ∈ A, (∀ R ∈ spec A, f ∈ β R) → ∃ c ∈ S, algebraMap K L f = (∏ i, x' i) * c) →

    (∃ vt : L → ℝ, vt 1 = 1 ∧ (∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1) ∧
      (∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) ∧
      (∀ a ∈ nonUnits S, vt a < 1) ∧ (∀ a ∈ A, vt (algebraMap K L a) = w.v a)) →
    ∃ (Jt : Set L) (J : IdealSheaf k K),
      Jt.Finite ∧ Jt ⊆ At ∧
      (∀ σ : L ≃ₐ[K] L, ∀ x ∈ Jt, σ x ∈ (Submodule.span At Jt : Set L)) ∧
      (∃ N : ℕ, ∀ f : Fin N → K, (∀ i, f i ∈ A ∧ ∀ R ∈ spec A, f i ∈ β R) →
        algebraMap K L (∏ i, f i) ∈ (Submodule.span At Jt : Set L)) ∧
      IsCoherentIdeal W J ∧ IsCosupportedIn W J β ∧

      S ∈ normalizedBlowup (spec At) (fun R => spanIn R Jt) ∧

      (∀ R ∈ normalizedBlowup W J, (∃ R₀ ∈ spec A, Dominates R R₀) ↔
        ∃ p ∈ normalizedBlowup (spec At) (fun R => spanIn R Jt), R = contraction (K := K) p) ∧

      contraction (K := K) S ∈ normalizedBlowup W J ∧ w.HasCenter (contraction (K := K) S) ∧
      ∀ p ∈ normalizedBlowup (spec At) (fun R => spanIn R Jt), contraction (K := K) p = contraction (K := K) S →
        ∃ σ : L ≃ₐ[K] L, p = S.map ((σ : L →ₐ[K] L).restrictScalars k)

end Foliation.Curves.GlobalStep
