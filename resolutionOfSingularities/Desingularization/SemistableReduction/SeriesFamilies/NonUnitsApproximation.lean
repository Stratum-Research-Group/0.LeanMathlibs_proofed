import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousNonUnits
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}
variable (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasMuWeight i μ lam ν)
  (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasMuWeight i μ w a → ∃ n : ℤ, w = n * lam)
include hb hG ht htop hinv hR hp hpU hν hνw hL

theorem exists_pow_mul_sub_mem_nonUnits_of_hasMuWeight {c : K'} (hcE : c ∈ E) {m : ℤ} (hcw : HasMuWeight i μ m c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      ν ^ N * c - x' ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  by_cases hcp : (⟨c, hcE⟩ : E) ∈ p
  · refine ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, ?_⟩⟩
    rw [sub_zero]
    have hcps := mem_largestHomogeneousIdealIn ht hinv ⟨m, hcw⟩ hcp
    have hcn : c ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) :=
      ⟨le_localizationAt E _ hcE, fun h => (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp ⟨c, hcE⟩).1 h hcps⟩
    exact mul_mem_nonUnits hb hloc (hle (R'.pow_mem hν.1 N)) hcn
  · have hcU : Desingularization.LogRegularModels.IsUnitIn R' c := by
      by_contra h
      exact hcp ((hpU _).2 h)
    obtain ⟨n, -, hA, -⟩ := unit_eq_weightZero_mul_zpow hμ hν hνw hL hcU hcw
    refine ⟨(-n).toNat, fun N hN => ⟨ν ^ N * c, ?_, by rw [sub_self]; exact zero_mem_nonUnits _⟩⟩
    have hNn : 0 ≤ (N : ℤ) + n := by omega
    have e : ν ^ N * c = c * ν ^ (-n) * ν ^ ((N : ℤ) + n).toNat := by
      rw [← zpow_natCast ν ((N : ℤ) + n).toNat, Int.toNat_of_nonneg hNn, mul_assoc,
        ← zpow_add₀ hν.2.1, show -n + ((N : ℤ) + n) = (N : ℤ) by ring, zpow_natCast, mul_comm]
    rw [e]
    obtain ⟨f, hf, hf'⟩ := hA
    have h1 : c * ν ^ (-n) ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨f, hf, hf'⟩)
    have h2 : ν ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 _)

theorem exists_pow_mul_sub_mem_nonUnits {x : K'} (hx : x ∈ E) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      ν ^ N * x - x' ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  classical
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  obtain ⟨s, cc, hcc, rfl⟩ := hG.decomp (muGrading_inv_of_isMuInvariant i ht htop hinv) hx
  clear hx
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, by simpa using zero_mem_nonUnits _⟩⟩
  | insert a s ha ih =>
    obtain ⟨N₁, h₁⟩ := exists_pow_mul_sub_mem_nonUnits_of_hasMuWeight hb hG ht htop hinv hR hp hpU hν hνw hL (hcc a).2
      ((mem_muGrading_component_iff i ht htop a _).1 (hcc a).1)
    obtain ⟨N₂, h₂⟩ := ih
    refine ⟨max N₁ N₂, fun N hN => ?_⟩
    obtain ⟨x₁, hx₁, d₁⟩ := h₁ N (le_of_max_le_left hN)
    obtain ⟨x₂, hx₂, d₂⟩ := h₂ N (le_of_max_le_right hN)
    refine ⟨x₁ + x₂, Subalgebra.add_mem _ hx₁ hx₂, ?_⟩
    rw [Finset.sum_insert ha]
    have e : ν ^ N * (cc a + ∑ m ∈ s, cc m) - (x₁ + x₂) =
        (ν ^ N * cc a - x₁) + (ν ^ N * ∑ m ∈ s, cc m - x₂) := by ring
    rw [e]
    exact add_mem_nonUnits hb hloc d₁ d₂

theorem exists_adjoin_mul_sub_mem_nonUnits : ∀ f ∈ localizationAtLargestHomogeneousIdeal ht hinv p, ∃ n ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}),
      Desingularization.LogRegularModels.IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) e ∧ f * e - n ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  intro f hf
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hadj : Algebra.adjoin k (i '' (R'.comap i : Set K) ∪ {ν}) ≤ localizationAtLargestHomogeneousIdeal ht hinv p := by
    apply Algebra.adjoin_le
    rintro _ (⟨g, hg, rfl⟩ | h)
    · exact hle hg
    · rw [Set.mem_singleton_iff.1 h]
      exact hle hν.1
  obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff (largestHomogeneousIdealIn_isPrime ht hinv hp)).1 hf
  obtain ⟨Na, ha⟩ := exists_pow_mul_sub_mem_nonUnits hb hG ht htop hinv hR hp hpU hν hνw hL a.2
  obtain ⟨Nb, hb'⟩ := exists_pow_mul_sub_mem_nonUnits hb hG ht htop hinv hR hp hpU hν hνw hL b.2
  set N := max Na Nb
  obtain ⟨a', ha', da⟩ := ha N (le_max_left _ _)
  obtain ⟨b', hb'', db⟩ := hb' N (le_max_right _ _)
  have hbU := (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp b).2 hbq
  have hνS : Desingularization.LogRegularModels.IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) (ν ^ N) := by
    simpa using isUnitIn_zpow (LaurentEvaluation.isUnitIn_of_le hle hν) (N : ℤ)
  refine ⟨a', ha', b', hb'', isUnit_of_sub_mem_nonUnits hb hloc (isUnitIn_mul hνS hbU) (hadj hb'') db, ?_⟩
  have e : (a : K') / b * b' - a' = (ν ^ N * a - a') + -((a / b) * (ν ^ N * b - b')) := by
    field_simp [hbU.2.1]
    ring
  rw [e]
  exact add_mem_nonUnits hb hloc da (neg_mem_nonUnits hb hloc (mul_mem_nonUnits hb hloc hf db))

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
