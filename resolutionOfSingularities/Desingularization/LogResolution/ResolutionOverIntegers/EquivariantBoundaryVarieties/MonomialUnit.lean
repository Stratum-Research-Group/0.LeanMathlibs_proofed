import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem subset_spanIn (R : Subalgebra k K) (S : Set K) : S ⊆ spanIn R S := subset_span

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

theorem spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  fun _ hx => (span_le.2 h) hx

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := (span R S).smul_mem (⟨r, hr⟩ : R) hx
  simp only [Subalgebra.smul_def, smul_eq_mul] at this
  exact this

theorem add_mem_spanIn {R : Subalgebra k K} {S : Set K} {x y : K} (hx : x ∈ spanIn R S) (hy : y ∈ spanIn R S) :
    x + y ∈ spanIn R S := (span R S).add_mem hx hy

theorem zero_mem_spanIn (R : Subalgebra k K) (S : Set K) : (0 : K) ∈ spanIn R S := (span R S).zero_mem

theorem spanIn_subset_of_subset {R : Subalgebra k K} {S : Set K} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add _ _ _ _ h1 h2 => exact R.add_mem h1 h2
  | smul a y _ h1 =>
    simp only [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 h1

theorem spanIn_subset_of_closed {R : Subalgebra k K} {S N : Set K} (hS : S ⊆ N) (h0 : (0 : K) ∈ N)
    (hadd : ∀ x ∈ N, ∀ y ∈ N, x + y ∈ N) (hmul : ∀ r ∈ R, ∀ x ∈ N, r * x ∈ N) : spanIn R S ⊆ N := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact h0
  | add _ _ _ _ h1 h2 => exact hadd _ h1 _ h2
  | smul a y _ h1 =>
    simp only [Subalgebra.smul_def, smul_eq_mul]
    exact hmul _ a.2 _ h1

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {m x : K} : x ∈ spanIn R {m} ↔ ∃ c ∈ R, x = c * m := by
  rw [spanIn, SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by simp [Subalgebra.smul_def]⟩
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c, hc⟩, by simp [Subalgebra.smul_def]⟩

section
variable {R : Subalgebra k K} {πR : Set K}

def monomialUnit (C : LogCoordinates R πR) (a : Fin C.r → ℤ) : Kˣ := ∏ i, C.e i ^ a i

theorem monomialUnit_add (C : LogCoordinates R πR) (a b : Fin C.r → ℤ) : monomialUnit C (a + b) = monomialUnit C a * monomialUnit C b := by
  simp [monomialUnit, zpow_add, Finset.prod_mul_distrib]

theorem monomialUnit_nsmul (C : LogCoordinates R πR) (n : ℕ) (a : Fin C.r → ℤ) : monomialUnit C (n • a) = monomialUnit C a ^ n := by
  unfold monomialUnit
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]

theorem monomial_eq_monomialUnit (C : LogCoordinates R πR) (b : Fin C.r → ℕ) :
    monomial C.boundaryEquation b = ((monomialUnit C (fun i => (b i : ℤ)) : Kˣ) : K) := by
  simp [monomial, LogCoordinates.boundaryEquation, monomialUnit]

theorem monomial_add {r : ℕ} (x : Fin r → K) (a b : Fin r → ℕ) : monomial x (a + b) = monomial x a * monomial x b := by
  simp [monomial, pow_add, Finset.prod_mul_distrib]

theorem monomial_ne_zero (C : LogCoordinates R πR) (b : Fin C.r → ℕ) : monomial C.boundaryEquation b ≠ 0 := by
  rw [monomial_eq_monomialUnit]
  exact Units.ne_zero _

theorem natCast_mem_monoid (C : LogCoordinates R πR) (hs : IsPositiveOrthant C) (b : Fin C.r → ℕ) : (fun i => (b i : ℤ)) ∈ C.Q :=
  (hs _).2 fun i => Int.natCast_nonneg _

theorem monomial_mem (C : LogCoordinates R πR) (hs : IsPositiveOrthant C) (b : Fin C.r → ℕ) : monomial C.boundaryEquation b ∈ R := by
  rw [monomial_eq_monomialUnit]
  exact C.mem _ (natCast_mem_monoid C hs b)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
