import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.DerivativeIdeal.IdealSheafOrder
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule
open AlgebraicGeometry CategoryTheory

universe u

section

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid {R : Type u} [CommRing R] (a : R) : Submonoid (Associates R) where
  carrier := Associates.mk '' _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.logMonoid a
  one_mem' := ⟨1, ⟨0, by simp⟩, Associates.mk_one⟩
  mul_mem' := by
    rintro _ _ ⟨m, ⟨i, hm⟩, rfl⟩ ⟨n, ⟨j, hn⟩, rfl⟩
    exact ⟨m * n, ⟨i + j, by rw [pow_add]; exact mul_dvd_mul hm hn⟩, Associates.mk_mul_mk.symm⟩

structure _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule : Type (u + 1) where
  Φ : ℕ → ∀ (M : Type u) [CommMonoid M], Set M
  Ω : ℕ → ∀ (M : Type u) [CommMonoid M], Prop
  Φ_inv : ∀ (e : ℕ) (M N : Type u) [CommMonoid M] [CommMonoid N] (σ : M ≃* N) (c : M), σ c ∈ Φ e N ↔ c ∈ Φ e M
  Ω_inv : ∀ (e : ℕ) (M N : Type u) [CommMonoid M] [CommMonoid N] (_ : M ≃* N), Ω e N ↔ Ω e M
  Φ_one : ∀ (e : ℕ) (M : Type u) [CommMonoid M], (∀ c : M, c = 1) → (1 : M) ∈ Φ e M
  Ω_ex : ∀ (n : ℕ) (A : Fin n → CommRingCat.{u}) (a : ∀ i, A i), (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.IsLogRegularRing (A i) (a i) ∧ a i ≠ 0) →
    ∃ e : ℕ, ∀ i, Ω e ↥(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.divisorMonoid (a i))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DivisorMonoids.MonoidRule
