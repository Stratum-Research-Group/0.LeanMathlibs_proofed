import Desingularization.SemistableReduction.SeriesFamilies.LogMonomialSum
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (Gs : Finset (ExponentLattice r c))

noncomputable def generatorProduct (α : Gs → ℕ) : K' := ∏ x : Gs, logMonomial e y ν x ^ α x

def generatorProductWeight (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : ℤ := ∑ x : Gs, (α x : ℤ) * wt x

theorem generatorProduct_add (α β : Gs → ℕ) : generatorProduct e y ν Gs (α + β) = generatorProduct e y ν Gs α * generatorProduct e y ν Gs β := by
  simp [generatorProduct, pow_add, Finset.prod_mul_distrib]

theorem generatorProduct_zero : generatorProduct e y ν Gs 0 = 1 := by simp [generatorProduct]

theorem generatorProduct_single (x : Gs) (m : ℕ) : generatorProduct e y ν Gs (Pi.single x m) = logMonomial e y ν x ^ m := by
  classical
  unfold generatorProduct
  rw [Finset.prod_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProductWeight_add (wt : ExponentLattice r c →+ ℤ) (α β : Gs → ℕ) : generatorProductWeight Gs wt (α + β) = generatorProductWeight Gs wt α + generatorProductWeight Gs wt β := by
  simp [generatorProductWeight, add_mul, Finset.sum_add_distrib]

theorem generatorProductWeight_zero (wt : ExponentLattice r c →+ ℤ) : generatorProductWeight Gs wt 0 = 0 := by simp [generatorProductWeight]

theorem generatorProductWeight_single (wt : ExponentLattice r c →+ ℤ) (x : Gs) (m : ℕ) : generatorProductWeight Gs wt (Pi.single x m) = m * wt x := by
  classical
  unfold generatorProductWeight
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProduct_eq_logMonomial (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0) (α : Gs → ℕ) :
    generatorProduct e y ν Gs α = logMonomial e y ν (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  rw [logMonomial_sum e y ν hy0 hν0, generatorProduct]
  exact Finset.prod_congr rfl fun x _ => (logMonomial_nsmul e y ν hy0 hν0 _ _).symm

theorem generatorProductWeight_eq_weight_sum (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : generatorProductWeight Gs wt α = wt (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  unfold generatorProductWeight; rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
end

variable {E : Subalgebra k K'} (hb : SubalgebraSpectrumProperties k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsMuInvariant i μ E} {p : Ideal E} {g : K}
  (C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasMuWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasMuWeight i μ (wy j) (C.y j)) (hνw : HasMuWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonUnit : ∀ x ∈ Gs, x ∈ augmentedMonoid C.Q C.c ∧ logMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (logMonomial C.e C.y ν x))

variable (i μ) in
def generatorPowerSpan {r c : ℕ} (R' : Subalgebra k K') (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (wt : ExponentLattice r c →+ ℤ)
    (Gs : Finset (ExponentLattice r c)) (n : ℕ) (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {z | ∃ α : Gs → ℕ, n ≤ ∑ x, α x ∧
    ∃ b ∈ weightSubmodule i μ R' (l - generatorProductWeight Gs wt α), z = generatorProduct e y ν Gs α * b}

include hν hy0 hνw in
theorem generatorPowerSpan_le_characterSpan_sup_succ (hstep : ∀ l f, f ∈ weightSubmodule i μ R' l → f ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b})
    (hGQ : ∀ x ∈ Gs, x ∈ augmentedMonoid C.Q C.c) (n : ℕ) (l : ℤ) :
    generatorPowerSpan i μ R' C.e C.y ν (weightHomOfWeights we wy lam) Gs n l ≤
      characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔ generatorPowerSpan i μ R' C.e C.y ν (weightHomOfWeights we wy lam) Gs (n + 1) l := by
  classical
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨b1, hb1, b2, hb2, rfl⟩ := Submodule.mem_sup.1 (hstep _ b hbV)
  rw [mul_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · rw [generatorProduct_eq_logMonomial _ _ _ _ hy0 hν.2.1]
    have hQ : ∑ x : Gs, α x • (x : ExponentLattice C.r C.c) ∈ augmentedMonoid C.Q C.c :=
      sum_mem_augmentedMonoid _ _ fun x _ => nsmul_mem_augmentedMonoid (hGQ x x.2) _
    have := logMonomial_mul_mem_characterSpan ht hinv C hν hy0 hνw hQ hb1
    convert this using 2
    rw [← generatorProductWeight_eq_weight_sum]; ring
  · clear hbV
    induction hb2 using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨x, hx, b', hb', rfl⟩ := hz'
      apply Submodule.subset_span
      refine ⟨α + Pi.single ⟨x, hx⟩ 1, ?_, b', ?_, ?_⟩
      · simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib, Finset.sum_pi_single', if_pos (Finset.mem_univ _)]; omega
      · convert hb' using 2; rw [generatorProductWeight_add, generatorProductWeight_single]; push_cast; ring
      · rw [generatorProduct_add, generatorProduct_single]; ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
    | smul a b' _ hb'' =>
      have e : generatorProduct C.e C.y ν Gs α * (a • b') = a • (generatorProduct C.e C.y ν Gs α * b') := by
        simp only [Subalgebra.smul_def, smul_eq_mul]; ring
      rw [e]; exact Submodule.smul_mem _ a hb''

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
