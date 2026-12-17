import Desingularization.SemistableReduction.SeriesFamilies.LogMonomial
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')
theorem logMonomial_eq_laurentMonomial (a : Fin r → ℤ) : logMonomial e y ν (a, 0, 0) = LogCharts.laurentMonomial e a := by simp [logMonomial]
theorem logMonomial_single (j : Fin c) : logMonomial e y ν (0, Pi.single j 1, 0) = y j := by
  simp only [logMonomial, laurentMonomial_zero, one_mul, zpow_zero, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
theorem logMonomial_eq_zpow (n : ℤ) : logMonomial e y ν (0, 0, n) = ν ^ n := by simp [logMonomial, laurentMonomial_zero]
end

variable {E : Subalgebra k K'} (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p))) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k)

include hp hE in
theorem isPoint_localizationAtLargestHomogeneousIdeal : IsPoint (localizationAtLargestHomogeneousIdeal ht hinv p) := ⟨E, hE, localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp⟩

include hp hE hg hMonoidMonomialsAreMonomial in
theorem laurentMonomial_mem_and_mem_nonUnits_iff {a : Fin C.r → ℤ} (ha : a ∈ C.Q) :
    LogCharts.laurentMonomial C.e a ∈ localizationAtLargestHomogeneousIdeal ht hinv p ∧ (LogCharts.laurentMonomial C.e a ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) ↔ a ≠ 0) := by
  have hsub : principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ localizationAtLargestHomogeneousIdeal ht hinv p :=
    spanIn_subset_of_subset (Set.singleton_subset_iff.2 (le_localizationAt E _ hg))
  obtain ⟨h1, h2⟩ := hMonoidMonomialsAreMonomial K' (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) (isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE) hsub C a ha
  exact ⟨h1.1, h2⟩

theorem y_mem_nonUnits (j : Fin C.c) : C.y j ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  rw [C.maxl]; exact subset_spanIn _ _ (Or.inr ⟨j, rfl⟩)

variable (hey : ∀ j, IsMuHomogeneous i μ (C.e j : K')) (hyy : ∀ j, IsMuHomogeneous i μ (C.y j))
include hey in
theorem laurentMonomial_isMuHomogeneous (a : Fin C.r → ℤ) : IsMuHomogeneous i μ (LogCharts.laurentMonomial C.e a) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  choose we hwe using hey
  rw [laurentMonomial_eq_prod]
  exact ⟨_, hasMuWeight_prod i hμ _ _ _ fun j _ => hasMuWeight_zpow i hμ (hwe j) (a j)⟩

variable {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν)
include hb hG htop hR hpU hp hE hg hMonoidMonomialsAreMonomial hey hyy hν

theorem logMonomial_mem {x : ExponentLattice C.r C.c} (hx : x ∈ augmentedMonoid C.Q C.c) : logMonomial C.e C.y ν x ∈ R' := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  refine R'.mul_mem (R'.mul_mem ?_ ?_) (LaurentEvaluation.zpow_mem_of_isUnitIn hν _)
  · exact mem_of_isMuHomogeneous_of_mem_localization hb ht hinv hR hp hpU htop hG (laurentMonomial_isMuHomogeneous ht hinv C hey _) (laurentMonomial_mem_and_mem_nonUnits_iff ht hinv hp hE hg C hMonoidMonomialsAreMonomial hx.1).1
  · refine Subalgebra.prod_mem _ fun j _ => ?_
    have hyR : C.y j ∈ R' := mem_of_isMuHomogeneous_of_mem_localization hb ht hinv hR hp hpU htop hG (hyy j) (y_mem_nonUnits ht hinv C j).1
    have := hx.2 j
    rw [← Int.toNat_of_nonneg this, zpow_natCast]
    exact R'.pow_mem hyR _

theorem logMonomial_mem_nonUnits (hy0 : ∀ j, C.y j ≠ 0) {x : ExponentLattice C.r C.c} (hx : x ∈ augmentedMonoid C.Q C.c) (hx0 : x.1 ≠ 0 ∨ x.2.1 ≠ 0) :
    logMonomial C.e C.y ν x ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  rcases hx0 with h | h
  · have e : x = (x.1, 0, 0) + (0, x.2.1, x.2.2) := by ext <;> simp
    rw [e, logMonomial_add _ _ _ hy0 hν.2.1, logMonomial_eq_laurentMonomial, mul_comm]
    refine mul_mem_nonUnits hb hloc (hle (logMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hMonoidMonomialsAreMonomial hey hyy hν ?_))
      ((laurentMonomial_mem_and_mem_nonUnits_iff ht hinv hp hE hg C hMonoidMonomialsAreMonomial hx.1).2.2 h)
    exact ⟨C.Q.zero_mem, hx.2⟩
  · obtain ⟨j, hj⟩ : ∃ j, x.2.1 j ≠ 0 := by
      by_contra hc; push Not at hc; exact h (funext hc)
    have hpos : 1 ≤ x.2.1 j := by have := hx.2 j; omega
    have e : x = (x - (0, Pi.single j 1, 0)) + (0, Pi.single j 1, 0) := by simp
    rw [e, logMonomial_add _ _ _ hy0 hν.2.1, logMonomial_single]
    refine mul_mem_nonUnits hb hloc (hle (logMonomial_mem hb hG ht htop hinv hR hp hpU hE hg C hMonoidMonomialsAreMonomial hey hyy hν ?_))
      (y_mem_nonUnits ht hinv C j)
    refine ⟨by simpa using hx.1, fun j' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj; simp; omega
    · simp [Pi.single_apply, hjj]; exact hx.2 j'

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
