import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.HomogeneousNonunits
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra vk.integer K'}
variable (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K'))
  {lam : ℤ} {ν : K'} (hν : IsUnitIn R' ν) (hνw : HasWeight i μ lam ν)
  (hL : ∀ a w, IsUnitIn R' a → HasWeight i μ w a → ∃ n : ℤ, w = n * lam)
include hb hG ht htop hinv hR hp hpU hν hνw hL

theorem exists_pow_mul_sub_adjoin_mem_nonunitsIn_of_hasWeight {c : K'} (hcE : c ∈ E) {m : ℤ} (hcw : HasWeight i μ m c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}),
      ν ^ N * c - x' ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  by_cases hcp : (⟨c, hcE⟩ : E) ∈ p
  · refine ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, ?_⟩⟩
    rw [sub_zero]
    have hcps := mem_largestHomogeneousIdealIn ht hinv ⟨m, hcw⟩ hcp
    have hcn : c ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) :=
      ⟨le_localizationAt E _ hcE, fun h => (isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp ⟨c, hcE⟩).1 h hcps⟩
    exact mul_mem_nonunitsIn hb hloc (hle (R'.pow_mem hν.1 N)) hcn
  · have hcU : IsUnitIn R' c := by
      by_contra h
      exact hcp ((hpU _).2 h)
    obtain ⟨n, -, hA, -⟩ := exists_weightZero_mul_zpow_of_isUnitIn hμ hν hνw hL hcU hcw
    refine ⟨(-n).toNat, fun N hN => ⟨ν ^ N * c, ?_, by rw [sub_self]; exact zero_mem_nonunitsIn _⟩⟩
    have hNn : 0 ≤ (N : ℤ) + n := by omega
    have e : ν ^ N * c = c * ν ^ (-n) * ν ^ ((N : ℤ) + n).toNat := by
      rw [← zpow_natCast ν ((N : ℤ) + n).toNat, Int.toNat_of_nonneg hNn, mul_assoc, ← zpow_add₀ hν.2.1,
        show -n + ((N : ℤ) + n) = (N : ℤ) by ring, zpow_natCast, mul_comm]
    rw [e]
    obtain ⟨f, hf, hf'⟩ := hA
    have h1 : c * ν ^ (-n) ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_left _ ⟨f, hf, hf'⟩)
    have h2 : ν ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}) :=
      Algebra.subset_adjoin (Set.mem_union_right _ rfl)
    exact Subalgebra.mul_mem _ h1 (Subalgebra.pow_mem _ h2 _)

theorem exists_pow_mul_sub_adjoin_mem_nonunitsIn {x : K'} (hx : x ∈ E) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x' ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}),
      ν ^ N * x - x' ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  classical
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  obtain ⟨s, cc, hcc, rfl⟩ := hG.decomp (muGrading_isHomogeneousSubalgebra i ht htop hinv) hx
  clear hx
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun N _ => ⟨0, Subalgebra.zero_mem _, by simpa using zero_mem_nonunitsIn _⟩⟩
  | insert a s ha ih =>
    obtain ⟨N₁, h₁⟩ := exists_pow_mul_sub_adjoin_mem_nonunitsIn_of_hasWeight hb hG ht htop hinv hR hp hpU hν hνw hL (hcc a).2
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
    exact add_mem_nonunitsIn hb hloc d₁ d₂

theorem exists_mul_sub_adjoin_mem_nonunitsIn : ∀ f ∈ localizationAtLargestHomogeneousIdeal ht hinv p, ∃ n ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}),
    ∃ e ∈ Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}),
      IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) e ∧ f * e - n ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  intro f hf
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hadj : Algebra.adjoin vk.integer (i '' (R'.comap (i.restrictScalars vk.integer) : Set K) ∪ {ν}) ≤ localizationAtLargestHomogeneousIdeal ht hinv p := by
    apply Algebra.adjoin_le
    rintro _ (⟨g, hg, rfl⟩ | h)
    · exact hle hg
    · rw [Set.mem_singleton_iff.1 h]
      exact hle hν.1
  obtain ⟨a, b, hbq, rfl⟩ := (mem_localizationAt_iff (largestHomogeneousIdealIn_isPrime ht hinv hp)).1 hf
  obtain ⟨Na, ha⟩ := exists_pow_mul_sub_adjoin_mem_nonunitsIn hb hG ht htop hinv hR hp hpU hν hνw hL a.2
  obtain ⟨Nb, hb'⟩ := exists_pow_mul_sub_adjoin_mem_nonunitsIn hb hG ht htop hinv hR hp hpU hν hνw hL b.2
  set N := max Na Nb
  obtain ⟨a', ha', da⟩ := ha N (le_max_left _ _)
  obtain ⟨b', hb'', db⟩ := hb' N (le_max_right _ _)
  have hbU := (isUnitIn_localizationAtLargestHomogeneousIdeal_iff ht hinv hp b).2 hbq
  have hνS : IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) (ν ^ N) := by
    simpa using isUnitIn_zpow (WeightGenerators.isUnitIn_mono hle hν) (N : ℤ)
  refine ⟨a', ha', b', hb'', isUnitIn_of_sub_mem_nonunitsIn hb hloc (isUnitIn_mul hνS hbU) (hadj hb'') db, ?_⟩
  have e : (a : K') / b * b' - a' = (ν ^ N * a - a') + -((a / b) * (ν ^ N * b - b')) := by
    field_simp [hbU.2.1]
    ring
  rw [e]
  exact add_mem_nonunitsIn hb hloc da (neg_mem_nonunitsIn hb hloc (mul_mem_nonunitsIn hb hloc hf db))

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
