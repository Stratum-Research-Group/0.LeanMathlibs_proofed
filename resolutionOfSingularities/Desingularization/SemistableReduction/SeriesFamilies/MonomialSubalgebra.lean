import Desingularization.SemistableReduction.SeriesFamilies.WeightZeroCharacter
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

theorem weightZeroCharacter_eq_laurentMonomial_mul_prod (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c) :
    weightZeroCharacter D x = LogCharts.laurentMonomial (unitCoord D ψ) (ψ x).1 * ∏ j, regularCoord D ψ j ^ ((ψ x).2 j).toNat := by
  have hn := ((hmem x).mp hx).2
  have h : ψ x = ((ψ x).1, fun j => (((ψ x).2 j).toNat : ℤ)) := by
    refine Prod.ext rfl ?_
    funext j
    exact (Int.toNat_of_nonneg (hn j)).symm
  conv_lhs => rw [← ψ.symm_apply_apply x, h]
  exact weightZeroCharacter_symm_mk D ψ _ _

theorem symm_fst_mem_augmentedMonoid (a : Fin r₀ → ℤ) (ha : a ∈ Q'') : ((ψ.symm (a, 0) : D.wt.ker) : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c := by
  rw [hmem]; simp [ha]

theorem symm_single_mem_augmentedMonoid (j : Fin f) : ((ψ.symm (0, Pi.single j 1) : D.wt.ker) : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c := by
  rw [hmem]
  refine ⟨by simpa using Q''.zero_mem, fun l => ?_⟩
  simp only [AddEquiv.apply_symm_apply]
  by_cases h : l = j
  · subst h; simp
  · simp [Pi.single_apply, h]

theorem weightZeroCharacter_mem_comap (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c) : weightZeroCharacter D x ∈ R'.comap i := by
  rw [Subalgebra.mem_comap, apply_weightZeroCharacter]
  exact D.mem _ hx

theorem laurentMonomial_mem_comap (a : Fin r₀ → ℤ) (ha : a ∈ Q'') : LogCharts.laurentMonomial (unitCoord D ψ) a ∈ R'.comap i := by
  rw [← weightZeroCharacter_symm_fst]; exact weightZeroCharacter_mem_comap D ψ Q'' hmem _ (symm_fst_mem_augmentedMonoid D ψ Q'' hmem a ha)

theorem regularCoord_mem_comap (j : Fin f) : regularCoord D ψ j ∈ R'.comap i :=
  weightZeroCharacter_mem_comap D ψ Q'' hmem _ (symm_single_mem_augmentedMonoid D ψ Q'' hmem j)

theorem not_isUnit_weightZeroCharacter (x : D.wt.ker) (hx : (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c) (h0 : x ≠ 0) :
    ¬ Desingularization.LogRegularModels.IsUnitIn (R'.comap i) (weightZeroCharacter D x) := by
  intro ⟨h1, h2, h3⟩
  apply D.nonU _ hx x.2 (fun h => h0 (Subtype.ext h))
  rw [← apply_weightZeroCharacter]
  refine ⟨h1, (map_ne_zero i).mpr h2, ?_⟩
  rw [← map_inv₀]
  exact h3

theorem monoidSubalgebra_eq_monomialSubalgebra : monoidSubalgebra k (weightZeroCharacter D) {x : D.wt.ker | (x : ExponentLattice D.r D.c) ∈ augmentedMonoid D.Q D.c} D.W =
    LogCharts.monomialSubalgebra (unitCoord D ψ) Q'' (regularCoord D ψ) D.W := by
  apply le_antisymm
  · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
    · rintro t ⟨x, hx, rfl⟩
      rw [weightZeroCharacter_eq_laurentMonomial_mul_prod D ψ Q'' hmem x hx]
      refine Subalgebra.mul_mem _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, ((hmem x).mp hx).1, rfl⟩))) ?_
      refine Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
  · refine Algebra.adjoin_le (Set.union_subset (Set.union_subset ?_ ?_) ?_)
    · rintro t ⟨a, ha, rfl⟩
      rw [← weightZeroCharacter_symm_fst]
      exact Algebra.subset_adjoin (Or.inl ⟨_, symm_fst_mem_augmentedMonoid D ψ Q'' hmem a ha, rfl⟩)
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inl ⟨_, symm_single_mem_augmentedMonoid D ψ Q'' hmem j, rfl⟩)
    · rintro t ⟨j, rfl⟩
      exact Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)
end
end Desingularization.SemistableReduction.BallFamilies.QuotientUnramifiedOverMonomials
