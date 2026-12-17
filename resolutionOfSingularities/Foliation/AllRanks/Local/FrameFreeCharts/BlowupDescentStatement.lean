import Foliation.Curves.GlobalStep.GaloisQuotientBlowupStatement
namespace Foliation.AllRanks.Local.FrameFreeCharts end Foliation.AllRanks.Local.FrameFreeCharts

namespace Foliation.AllRanks.Local.GoodLocus
open Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

universe u

def _root_.Foliation.AllRanks.Local.FrameFreeCharts.NormalizedBlowupDescends : Prop :=
  ∀ (k K : Type u) [Field k] [CharZero k] [Field K] [Algebra k K]
    (W : Model k K) (_hW : IsNormalVariety W) (w : SeminormPoint k K),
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
  ∀ (Sβ : Set K), Sβ.Finite → Sβ ⊆ A →

    (∀ g ∈ Sβ, ∃ c ∈ S, algebraMap K L g = (∏ i, x' i) * c) →

    (∀ c ∈ Co, w.v (s c) ≠ 0) →

    (∃ vt : L → ℝ, vt 1 = 1 ∧ (∀ a ∈ S, 0 ≤ vt a ∧ vt a ≤ 1) ∧
      (∀ a ∈ S, ∀ b ∈ S, vt (a * b) = vt a * vt b ∧ vt (a + b) ≤ max (vt a) (vt b)) ∧
      (∀ a ∈ nonUnits S, vt a < 1) ∧ (∀ a ∈ A, vt (algebraMap K L a) = w.v a)) →
    ∃ (SA : Set K) (J : IdealSheaf k K),
      SA.Finite ∧ SA ⊆ A ∧ (∃ f ∈ SA, f ≠ 0) ∧

      (∃ M : ℕ, ∀ f : Fin M → K, (∀ i, f i ∈ spanIn A Sβ) → (∏ i, f i) ∈ spanIn A SA) ∧

      IsCoherentIdeal W J ∧ (∀ R ∈ spec A, J R = spanIn R SA) ∧
      (∀ π : IdealSheaf k K, IsCoherentIdeal W π → IsCosupportedIn (spec A) (fun R => spanIn R SA) (pullback W π) → IsCosupportedIn W J π) ∧

      S ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)) ∧

      (∀ R ∈ normalizedBlowup W J, (∃ R₀ ∈ spec A, Dominates R R₀) ↔
        ∃ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)), R = contraction (K := K) p) ∧

      contraction (K := K) S ∈ normalizedBlowup W J ∧ w.HasCenter (contraction (K := K) S) ∧
      (∀ p ∈ normalizedBlowup (spec At) (fun R => spanIn R (algebraMap K L '' SA)), contraction (K := K) p = contraction (K := K) S →
        ∃ σ : L ≃ₐ[K] L, p = S.map ((σ : L →ₐ[K] L).restrictScalars k)) ∧

      (∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧
        spanIn S (algebraMap K L '' SA) = spanIn S {u * ∏ i, x' i ^ e i}) ∧

      (∀ h ∈ contraction (K := K) S, ∃ f ∈ A, ∃ g ∈ A, g ≠ 0 ∧ h = f / g ∧
        ∃ (u : L) (e : Fin r → ℕ), u ∈ S ∧ u ≠ 0 ∧ u⁻¹ ∈ S ∧ algebraMap K L g = u * ∏ i, x' i ^ e i)

end Foliation.AllRanks.Local.GoodLocus
