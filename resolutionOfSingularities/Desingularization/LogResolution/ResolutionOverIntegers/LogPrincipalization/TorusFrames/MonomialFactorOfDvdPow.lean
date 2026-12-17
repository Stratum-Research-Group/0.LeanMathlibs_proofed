import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.MonomialFactorConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalExponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialHullInChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadicalOfMonomial
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

namespace MonomialDivisibility
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem mem_spanIn_singleton_iff {R : Subalgebra Λ K} {m z : K} : z ∈ spanIn R {m} ↔ ∃ r : R, (r : K) * m = z := by
  unfold spanIn
  simp only [SetLike.mem_coe, Submodule.mem_span_singleton]
  rfl

theorem monomial_single {r : ℕ} (x : Fin r → K) (i : Fin r) (n : ℕ) : monomial x (Pi.single i n) = x i ^ n := by
  unfold monomial
  rw [Finset.prod_eq_single i (fun b _ hb => by rw [Pi.single_eq_of_ne hb, pow_zero])
    (fun h => absurd (Finset.mem_univ i) h), Pi.single_eq_same]

theorem monomial_eq_pow_mul_update_zero {r : ℕ} (x : Fin r → K) (μ : Fin r → ℕ) (i : Fin r) :
    monomial x μ = x i ^ μ i * monomial x (Function.update μ i 0) := by
  unfold monomial
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ Function.update μ i 0 j) (Finset.mem_univ i)]
  simp only [Function.update_self, pow_zero, one_mul]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem mem_of_pow_mem_of_prime {R : Subalgebra Λ K} {P : Set K} (hP : ∀ f ∈ R, ∀ g ∈ R, f * g ∈ P → f ∈ P ∨ g ∈ P)
    {g : K} (hg : g ∈ R) : ∀ n : ℕ, 0 < n → g ^ n ∈ P → g ∈ P := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _ h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using h
    · rw [pow_succ] at h
      rcases hP _ (pow_mem hg n) _ hg h with h1 | h1
      · exact ih hn h1
      · exact h1

end
end MonomialDivisibility

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
