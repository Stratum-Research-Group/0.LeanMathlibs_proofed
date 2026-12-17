import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.LaurentCharacterProducts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (Gs : Finset (k × ExponentLattice r c))

noncomputable def generatorProduct (α : Gs → ℕ) : K' := ∏ x : Gs, term (laurentCharacter e y ν) (x : k × ExponentLattice r c) ^ α x

def generatorProductWeight (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : ℤ := ∑ x : Gs, (α x : ℤ) * wt (x : k × ExponentLattice r c).2

theorem generatorProduct_add (α β : Gs → ℕ) : generatorProduct e y ν Gs (α + β) = generatorProduct e y ν Gs α * generatorProduct e y ν Gs β := by
  simp [generatorProduct, pow_add, Finset.prod_mul_distrib]

theorem generatorProduct_zero : generatorProduct e y ν Gs 0 = 1 := by simp [generatorProduct]

open scoped Classical in
theorem generatorProduct_single (x : Gs) (m : ℕ) : generatorProduct e y ν Gs (Pi.single x m) = term (laurentCharacter e y ν) (x : k × ExponentLattice r c) ^ m := by
  unfold generatorProduct
  rw [Finset.prod_eq_single x]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem generatorProductWeight_add (wt : ExponentLattice r c →+ ℤ) (α β : Gs → ℕ) : generatorProductWeight Gs wt (α + β) = generatorProductWeight Gs wt α + generatorProductWeight Gs wt β := by
  simp [generatorProductWeight, add_mul, Finset.sum_add_distrib]

theorem generatorProductWeight_zero (wt : ExponentLattice r c →+ ℤ) : generatorProductWeight Gs wt 0 = 0 := by simp [generatorProductWeight]

open scoped Classical in
theorem generatorProductWeight_single (wt : ExponentLattice r c →+ ℤ) (x : Gs) (m : ℕ) : generatorProductWeight Gs wt (Pi.single x m) = m * wt (x : k × ExponentLattice r c).2 := by
  unfold generatorProductWeight
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb
    simp [Pi.single_apply, hb]
  · simp

theorem generatorProduct_eq_term (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0) (α : Gs → ℕ) :
    generatorProduct e y ν Gs α = term (laurentCharacter e y ν) (∏ x : Gs, (x : k × ExponentLattice r c).1 ^ α x, ∑ x : Gs, α x • (x : k × ExponentLattice r c).2) := by
  rw [term_laurentCharacter_prod e y ν hy0 hν0 Finset.univ (fun x : Gs => (((x : k × ExponentLattice r c).1 ^ α x, α x • (x : k × ExponentLattice r c).2) : k × ExponentLattice r c)), generatorProduct]
  exact Finset.prod_congr rfl fun x _ => (term_laurentCharacter_pow e y ν hy0 hν0 _ _).symm

theorem generatorProductWeight_eq (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : generatorProductWeight Gs wt α = wt (∑ x : Gs, α x • (x : k × ExponentLattice r c).2) := by
  unfold generatorProductWeight
  rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
end

variable {E : Subalgebra vk.integer K'} (hb : SpecLocalizationProperties vk) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra vk.integer K'} (hloc : IsLocalSubalgebra R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : IsUnitIn E (μ ^ M * i c)) {hinv : IsWeightInvariant i μ E} {p : Ideal E} {g : K}
  (C : LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasWeight i μ (wy j) (C.y j)) (hνw : HasWeight i μ lam ν)
  (Gs : Finset (k × ExponentLattice C.r C.c))
  (hGensNonUnitTerm : ∀ x ∈ Gs, x ∈ extendedExponentMonoid C.monoid C.c ∧ term (laurentCharacter C.e C.y ν) x ∈ R' ∧ ¬ IsUnitIn R' (term (laurentCharacter C.e C.y ν) x))

variable (i μ) in
def generatorPowerSpan {r c : ℕ} (R' : Subalgebra vk.integer K') (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (wt : ExponentLattice r c →+ ℤ)
    (Gs : Finset (k × ExponentLattice r c)) (n : ℕ) (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {z | ∃ α : Gs → ℕ, n ≤ ∑ x, α x ∧
    ∃ b ∈ weightSubmodule i μ R' (l - generatorProductWeight Gs wt α), z = generatorProduct e y ν Gs α * b}

include hGensNonUnitTerm in
theorem generatorProduct_mem (γ : Gs → ℕ) : generatorProduct C.e C.y ν Gs γ ∈ R' :=
  Subalgebra.prod_mem _ fun x _ => R'.pow_mem (hGensNonUnitTerm x x.2).2.1 _

include hwe hwy hνw in
theorem hasWeight_generatorProduct (γ : Gs → ℕ) : HasWeight i μ (generatorProductWeight Gs (linearWeight we wy lam) γ) (generatorProduct C.e C.y ν Gs γ) :=
  hasWeight_prod i (MuPowerGradings.ne_zero_of_transcendental i μ ht) _ _ _ fun x _ =>
    hasWeight_pow i (MuPowerGradings.ne_zero_of_transcendental i μ ht) (hasWeight_term_laurentCharacter _ _ _ (MuPowerGradings.ne_zero_of_transcendental i μ ht) hwe hwy hνw (x : k × ExponentLattice C.r C.c)) (γ x)

include hν hy0 hwe hwy hνw hGensNonUnitTerm in
theorem generatorPowerSpan_le_sup_succ (hstep : ∀ l f, f ∈ weightSubmodule i μ R' l → f ∈ (termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l) ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - linearWeight we wy lam x.2), z = term (laurentCharacter C.e C.y ν) x * b})
    (n : ℕ) (l : ℤ) :
    generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs n l ≤
      (termSpan (i := i) R' C.monoid (laurentCharacter C.e C.y ν) (linearWeight we wy lam) l ⊔ nonUnitWeightSubmodule (i := i) (μ := μ) hb hloc l) ⊔ generatorPowerSpan i μ R' C.e C.y ν (linearWeight we wy lam) Gs (n + 1) l := by
  classical
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨b12, hb12, b2, hb2, rfl⟩ := Submodule.mem_sup.1 (hstep _ b hbV)
  obtain ⟨b1, hb1, b3, hb3, rfl⟩ := Submodule.mem_sup.1 hb12
  rw [mul_add, mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)))
    (Submodule.mem_sup_right ?_)
  · rw [generatorProduct_eq_term C.e C.y ν Gs hy0 hν.2.1]
    have hQ : ((∏ x : Gs, (x : k × ExponentLattice C.r C.c).1 ^ α x, ∑ x : Gs, α x • (x : k × ExponentLattice C.r C.c).2) : k × ExponentLattice C.r C.c) ∈ extendedExponentMonoid C.monoid C.c :=
      prod_sum_mem_extendedExponentMonoid Finset.univ (fun x : Gs => (((x : k × ExponentLattice C.r C.c).1 ^ α x, α x • (x : k × ExponentLattice C.r C.c).2) : k × ExponentLattice C.r C.c))
        fun x _ => pow_nsmul_mem_extendedExponentMonoid (hGensNonUnitTerm x x.2).1 _
    have := term_mul_mem_termSpan ht hinv C hν hy0 hνw hQ hb1
    convert this using 2
    rw [← generatorProductWeight_eq]
    ring
  · have := mul_mem_nonUnitIdeal_smul_weightSubmodule hb hloc ht (generatorProduct_mem ht C Gs hGensNonUnitTerm α) (hasWeight_generatorProduct ht C hwe hwy hνw Gs α) hb3
    rwa [sub_add_cancel] at this
  · clear hbV hb12
    induction hb2 using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨x, hx, b', hb', rfl⟩ := hz'
      apply Submodule.subset_span
      refine ⟨α + Pi.single ⟨x, hx⟩ 1, ?_, b', ?_, ?_⟩
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]
        omega
      · convert hb' using 2
        rw [generatorProductWeight_add, generatorProductWeight_single]
        push_cast
        ring
      · rw [generatorProduct_add, generatorProduct_single]
        ring
    | zero =>
      rw [mul_zero]
      exact Submodule.zero_mem _
    | add a b' _ _ ha hb'' =>
      rw [mul_add]
      exact Submodule.add_mem _ ha hb''
    | smul a b' _ hb'' =>
      have e : generatorProduct C.e C.y ν Gs α * (a • b') = a • (generatorProduct C.e C.y ν Gs α * b') := by
        simp only [Subalgebra.smul_def, smul_eq_mul]
        ring
      rw [e]
      exact Submodule.smul_mem _ a hb''

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogeneousLogCoordinates
