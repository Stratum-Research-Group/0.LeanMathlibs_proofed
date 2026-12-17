import Desingularization.SemistableReduction.SeriesFamilies.MonomialSubalgebra
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}
variable (D : HomogeneousLogCoordinates i μ M g R') {r₀ f : ℕ} (ψ : D.wt.ker ≃+ (Fin r₀ → ℤ) × (Fin f → ℤ))
  (Q'' : AddSubmonoid (Fin r₀ → ℤ))
  (hmem : ∀ x : D.wt.ker, (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j)
include hmem

noncomputable def maximalIdealGenerators : Set K :=
  {f | ∃ a ∈ Q'', a ≠ 0 ∧ f = ((∏ l, unitCoord D ψ l ^ a l : Kˣ) : K)} ∪ Set.range (regularCoord D ψ)

theorem maximalIdealGenerators_subset_nonUnits : maximalIdealGenerators D ψ Q'' ⊆ Desingularization.LogRegularModels.nonUnits (R'.comap i) := by
  rintro t (⟨a, ha, h0, rfl⟩ | ⟨j, rfl⟩)
  · refine ⟨laurentMonomial_mem_comap D ψ Q'' hmem a ha, ?_⟩
    have := not_isUnit_weightZeroCharacter D ψ Q'' hmem _ (symm_fst_mem_augmentedMonoid D ψ Q'' hmem a ha)
      (fun h => h0 (by simpa using congrArg (fun z => (ψ z).1) h))
    rwa [weightZeroCharacter_symm_fst] at this
  · refine ⟨regularCoord_mem_comap D ψ Q'' hmem j, ?_⟩
    refine not_isUnit_weightZeroCharacter D ψ Q'' hmem _ (symm_single_mem_augmentedMonoid D ψ Q'' hmem j) (fun h => ?_)
    have := congrArg (fun z => (ψ z).2 j) h
    simp at this

theorem weightZeroCharacter_mem_idealSpan_maximalIdealGenerators (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c) (h0 : x ≠ 0) :
    weightZeroCharacter D x ∈ Desingularization.LogRegularModels.spanIn (R'.comap i) (maximalIdealGenerators D ψ Q'') := by
  rw [weightZeroCharacter_eq_laurentMonomial_mul_prod D ψ Q'' hmem x hx]
  have hP : (∏ j, regularCoord D ψ j ^ ((ψ x).2 j).toNat) ∈ R'.comap i :=
    Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ (regularCoord_mem_comap D ψ Q'' hmem j) _
  by_cases ha : (ψ x).1 = 0
  · have hn : ∃ j, (ψ x).2 j ≠ 0 := by
      by_contra hc
      push Not at hc
      apply h0
      apply ψ.injective
      rw [map_zero]
      exact Prod.ext ha (funext hc)
    obtain ⟨j, hj⟩ := hn
    have hj1 : 1 ≤ ((ψ x).2 j).toNat := by
      have := ((hmem x).mp hx).2 j
      omega
    rw [ha]
    have hm0 : LogCharts.laurentMonomial (unitCoord D ψ) 0 = 1 := by simp [LogCharts.laurentMonomial]
    rw [hm0, one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    obtain ⟨m, hm⟩ : ∃ m, ((ψ x).2 j).toNat = m + 1 := ⟨_, (Nat.sub_add_cancel hj1).symm⟩
    have hrest : regularCoord D ψ j ^ m * ∏ l ∈ Finset.univ.erase j, regularCoord D ψ l ^ ((ψ x).2 l).toNat ∈ R'.comap i :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (regularCoord_mem_comap D ψ Q'' hmem j) _)
        (Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (regularCoord_mem_comap D ψ Q'' hmem l) _)
    have : regularCoord D ψ j ^ ((ψ x).2 j).toNat * ∏ l ∈ Finset.univ.erase j, regularCoord D ψ l ^ ((ψ x).2 l).toNat =
        (⟨_, hrest⟩ : R'.comap i) • regularCoord D ψ j := by
      rw [Subalgebra.smul_def, smul_eq_mul]
      change _ = (regularCoord D ψ j ^ m * ∏ l ∈ Finset.univ.erase j, regularCoord D ψ l ^ ((ψ x).2 l).toNat) * regularCoord D ψ j
      rw [hm, pow_succ]
      ring
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨j, rfl⟩))
  · have : LogCharts.laurentMonomial (unitCoord D ψ) (ψ x).1 * ∏ j, regularCoord D ψ j ^ ((ψ x).2 j).toNat =
        (⟨_, hP⟩ : R'.comap i) • LogCharts.laurentMonomial (unitCoord D ψ) (ψ x).1 := by
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨_, ((hmem x).mp hx).1, ha, rfl⟩))
end
end Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
