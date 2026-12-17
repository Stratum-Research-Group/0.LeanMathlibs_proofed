import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentCharacter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.MonomialTerm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')

theorem laurentCharacter_eq_laurentMonomial (a : Fin r → ℤ) : laurentCharacter e y ν (a, 0, 0) = LogCharts.laurentMonomial e a := by simp [laurentCharacter]

theorem laurentCharacter_single (j : Fin c) : laurentCharacter e y ν (0, Pi.single j 1, 0) = y j := by
  simp only [laurentCharacter, laurentMonomial_zero, one_mul, zpow_zero, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem laurentCharacter_eq_zpow (n : ℤ) : laurentCharacter e y ν (0, 0, n) = ν ^ n := by simp [laurentCharacter, laurentMonomial_zero]
end

variable {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) (hG : GradedSubalgebraProperties vk) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsWeightInvariant i μ E)
  {R' : Subalgebra vk.integer K'} (hR : R' ∈ spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ IsUnitIn R' (a : K')) (hE : GlobalPrincipalization.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p))) (hTermMemMonomialsAndNonUnitIff : LogCharts.TermMemMonomialsAndNonUnitIff vk)

include hp hE in
theorem isPoint_localizationAtLargestHomogeneousIdeal : IsPoint (localizationAtLargestHomogeneousIdeal ht hinv p) := ⟨E, hE, localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp⟩

include hp hE hg hTermMemMonomialsAndNonUnitIff in
theorem monomialTerm_mem_and_mem_nonunitsIn_iff {q : k × (Fin C.r → ℤ)} (hq : q ∈ C.monoid) (h0 : q.1 ≠ 0) :
    monomialTerm C.e q ∈ localizationAtLargestHomogeneousIdeal ht hinv p ∧ (monomialTerm C.e q ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) ↔ (q.1⁻¹, -q.2) ∉ C.monoid) := by
  have hsub : principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ localizationAtLargestHomogeneousIdeal ht hinv p :=
    span_subset_of_subset (Set.singleton_subset_iff.2 (le_localizationAt E _ hg))
  obtain ⟨h1, h2⟩ := hTermMemMonomialsAndNonUnitIff K' (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) (isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE) hsub C q hq h0
  exact ⟨h1.1, h2⟩

theorem freeParameters_mem_nonunitsIn (j : Fin C.c) : C.y j ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  rw [C.maxl]
  exact subset_span _ _ (Or.inr ⟨j, rfl⟩)

variable (hey : ∀ j, IsWeightHomogeneous i μ (C.e j : K')) (hyy : ∀ j, IsWeightHomogeneous i μ (C.y j))

include hey in
theorem isWeightHomogeneous_laurentMonomial (a : Fin C.r → ℤ) : IsWeightHomogeneous i μ (LogCharts.laurentMonomial C.e a) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  choose we hwe using hey
  rw [laurentMonomial_eq_prod_zpow]
  exact ⟨_, hasWeight_prod i hμ _ _ _ fun j _ => hasWeight_zpow i hμ (hwe j) (a j)⟩

include hey in
theorem isWeightHomogeneous_monomialTerm (q : k × (Fin C.r → ℤ)) : IsWeightHomogeneous i μ (monomialTerm C.e q) := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  obtain ⟨w, hw⟩ := isWeightHomogeneous_laurentMonomial ht hinv C hey q.2
  refine ⟨0 + w, ?_⟩
  show HasWeight i μ (0 + w) (algebraMap k K' q.1 * LogCharts.laurentMonomial C.e q.2)
  rw [← i.commutes q.1]
  exact hasWeight_mul i hμ (hasWeight_zero_apply i _) hw

theorem term_laurentCharacter {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (x : k × ExponentLattice r c) :
    term (laurentCharacter e y ν) x = monomialTerm e (x.1, x.2.1) * (∏ j, y j ^ x.2.2.1 j) * ν ^ x.2.2.2 := by
  show algebraMap k K' x.1 * (LogCharts.laurentMonomial e x.2.1 * (∏ j, y j ^ x.2.2.1 j) * ν ^ x.2.2.2) =
    algebraMap k K' x.1 * LogCharts.laurentMonomial e x.2.1 * (∏ j, y j ^ x.2.2.1 j) * ν ^ x.2.2.2
  ring

variable {lam : ℤ} {ν : K'} (hν : IsUnitIn R' ν)
include hb hG htop hR hpU hp hE hg hTermMemMonomialsAndNonUnitIff hey hyy hν

theorem term_laurentCharacter_mem {x : k × ExponentLattice C.r C.c} (hx : x ∈ extendedExponentMonoid C.monoid C.c) : term (laurentCharacter C.e C.y ν) x ∈ R' := by
  have hμ : μ ≠ 0 := MuPowerGradings.ne_zero_of_transcendental i μ ht
  rw [term_laurentCharacter]
  refine R'.mul_mem (R'.mul_mem ?_ ?_) (WeightGenerators.zpow_mem_of_isUnitIn hν _)
  · exact mem_of_isWeightHomogeneous_of_mem hb ht hinv hR hp hpU htop hG (isWeightHomogeneous_monomialTerm ht hinv C hey _)
      (monomialTerm_mem_and_mem_nonunitsIn_iff ht hinv hp hE hg C hTermMemMonomialsAndNonUnitIff hx.2.1 hx.1).1
  · refine Subalgebra.prod_mem _ fun j _ => ?_
    have hyR : C.y j ∈ R' := mem_of_isWeightHomogeneous_of_mem hb ht hinv hR hp hpU htop hG (hyy j) (freeParameters_mem_nonunitsIn ht hinv C j).1
    have := hx.2.2 j
    rw [← Int.toNat_of_nonneg this, zpow_natCast]
    exact R'.pow_mem hyR _

theorem term_laurentCharacter_mem_nonunitsIn (hy0 : ∀ j, C.y j ≠ 0) {x : k × ExponentLattice C.r C.c} (hx : x ∈ extendedExponentMonoid C.monoid C.c)
    (hx0 : (x.1⁻¹, -x.2.1) ∉ C.monoid ∨ x.2.2.1 ≠ 0) :
    term (laurentCharacter C.e C.y ν) x ∈ nonunitsIn (localizationAtLargestHomogeneousIdeal ht hinv p) := by
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  rcases hx0 with h | h
  · have h1 : ((1 : k), ((0 : Fin C.r → ℤ), x.2.2.1, x.2.2.2)) ∈ extendedExponentMonoid C.monoid C.c :=
      ⟨one_ne_zero, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid, hx.2.2⟩
    have h2 := term_laurentCharacter_mem hb hG ht htop hinv hR hp hpU hE hg C hTermMemMonomialsAndNonUnitIff hey hyy hν h1
    have e : term (laurentCharacter C.e C.y ν) x =
        term (laurentCharacter C.e C.y ν) ((1 : k), ((0 : Fin C.r → ℤ), x.2.2.1, x.2.2.2)) * monomialTerm C.e (x.1, x.2.1) := by
      rw [term_laurentCharacter, term_laurentCharacter, Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.monomialTerm_const, map_one]
      ring
    rw [e]
    exact mul_mem_nonunitsIn hb hloc (hle h2) ((monomialTerm_mem_and_mem_nonunitsIn_iff ht hinv hp hE hg C hTermMemMonomialsAndNonUnitIff hx.2.1 hx.1).2.2 h)
  · obtain ⟨j, hj⟩ : ∃ j, x.2.2.1 j ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    have hpos : 1 ≤ x.2.2.1 j := by
      have := hx.2.2 j
      omega
    have e : x.2 = (x.2 - (0, Pi.single j 1, 0)) + (0, Pi.single j 1, 0) := by simp
    have e2 : term (laurentCharacter C.e C.y ν) x =
        term (laurentCharacter C.e C.y ν) (x.1, x.2 - (0, Pi.single j 1, 0)) * C.y j := by
      show algebraMap k K' x.1 * laurentCharacter C.e C.y ν x.2 =
        algebraMap k K' x.1 * laurentCharacter C.e C.y ν (x.2 - (0, Pi.single j 1, 0)) * C.y j
      rw [mul_assoc, ← laurentCharacter_single C.e C.y ν j, ← laurentCharacter_add _ _ _ hy0 hν.2.1, ← e]
    rw [e2]
    refine mul_mem_nonunitsIn hb hloc (hle (term_laurentCharacter_mem hb hG ht htop hinv hR hp hpU hE hg C hTermMemMonomialsAndNonUnitIff hey hyy hν ?_))
      (freeParameters_mem_nonunitsIn ht hinv C j)
    refine ⟨hx.1, by simpa using hx.2.1, fun j' => ?_⟩
    by_cases hjj : j' = j
    · subst hjj
      simp
      omega
    · simp [Pi.single_apply, hjj]
      exact hx.2.2 j'

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
