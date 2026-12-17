import Desingularization.SemistableReduction.SeriesFamilies.GeneratorProduct
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}
variable {E : Subalgebra k K'} (hb : SubalgebraSpectrumProperties k) (ht : Transcendental i.fieldRange μ)
  {R' : Subalgebra k K'} (hloc : IsLocalSubalgebra R') (hle : E ≤ R') {M : ℕ} (hM : 0 < M) {c : K}
  (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) {hinv : IsMuInvariant i μ E} {p : Ideal E} {g : K}
  (C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasMuWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasMuWeight i μ (wy j) (C.y j)) (hνw : HasMuWeight i μ lam ν)
  (Gs : Finset (ExponentLattice C.r C.c))
  (hGensNonUnit : ∀ x ∈ Gs, x ∈ augmentedMonoid C.Q C.c ∧ logMonomial C.e C.y ν x ∈ R' ∧ ¬ Desingularization.LogRegularModels.IsUnitIn R' (logMonomial C.e C.y ν x))
  (hstep : ∀ l f, f ∈ weightSubmodule i μ R' l → f ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔
      Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b})

include hν hy0 hνw hGensNonUnit hstep in
theorem weightSubmodule_le_characterSpan_sup_generatorPowerSpan (n : ℕ) (l : ℤ) : weightSubmodule i μ R' l ≤ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔
    generatorPowerSpan i μ R' C.e C.y ν (weightHomOfWeights we wy lam) Gs n l := by
  induction n with
  | zero =>
    intro f hf
    apply Submodule.mem_sup_right
    apply Submodule.subset_span
    exact ⟨0, Nat.zero_le _, f, by simpa [generatorProductWeight_zero] using hf, by rw [generatorProduct_zero, one_mul]⟩
  | succ n ih =>
    exact ih.trans (sup_le le_sup_left (generatorPowerSpan_le_characterSpan_sup_succ ht C hν hy0 hνw Gs hstep (fun x hx => (hGensNonUnit x hx).1) n l))

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonUnit in
theorem generatorPowerSpan_le_nonUnitsIdeal_smul (l : ℤ) : generatorPowerSpan i μ R' C.e C.y ν (weightHomOfWeights we wy lam) Gs (Gs.card * M + 1) l ≤
    nonUnitsIdeal (i := i) hb hloc • weightSubmodule i μ R' l := by
  classical
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  rw [generatorPowerSpan, Submodule.span_le]
  rintro z ⟨α, hα, b, hbV, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, M ≤ α x := by
    by_contra h
    push Not at h
    have h1 : ∑ x, α x ≤ ∑ _x : Gs, M := Finset.sum_le_sum fun x _ => (h x).le
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul] at h1
    omega
  set β : Gs → ℕ := α - Pi.single x M with hβ
  have hαβ : α = β + Pi.single x M := by
    funext x'
    by_cases h : x' = x
    · subst h; simp [hβ]; omega
    · simp [hβ, h]
  have hgpR : ∀ γ : Gs → ℕ, generatorProduct C.e C.y ν Gs γ ∈ R' := fun γ =>
    Subalgebra.prod_mem _ fun x _ => R'.pow_mem (hGensNonUnit x x.2).2.1 _
  have hgpw : ∀ γ : Gs → ℕ, HasMuWeight i μ (generatorProductWeight Gs (weightHomOfWeights we wy lam) γ) (generatorProduct C.e C.y ν Gs γ) := fun γ =>
    hasMuWeight_prod i hμ _ _ _ fun x _ => hasMuWeight_pow i hμ (logMonomial_hasMuWeight _ _ _ hμ hwe hwy hνw x) (γ x)
  have hb2 : generatorProduct C.e C.y ν Gs β * b ∈ weightSubmodule i μ R' (l - M * weightHomOfWeights we wy lam x) := by
    refine ⟨R'.mul_mem (hgpR β) hbV.1, ?_⟩
    have := hasMuWeight_mul i hμ (hgpw β) hbV.2
    convert this using 1
    rw [hαβ, generatorProductWeight_add, generatorProductWeight_single]; ring
  have := pow_mul_mem_nonUnitsIdeal_smul_weightSubmodule hb hloc hle ht hM hu (hGensNonUnit x x.2).2.1 (hGensNonUnit x x.2).2.2 (logMonomial_hasMuWeight _ _ _ hμ hwe hwy hνw x) hb2
  rw [show l - M * weightHomOfWeights we wy lam x + M * weightHomOfWeights we wy lam x = l by ring] at this
  have e : generatorProduct C.e C.y ν Gs α * b = logMonomial C.e C.y ν x ^ M * (generatorProduct C.e C.y ν Gs β * b) := by
    rw [hαβ, generatorProduct_add, generatorProduct_single]; ring
  rw [SetLike.mem_coe, e]; exact this

include hb hloc hle hM hu ht hν hy0 hwe hwy hνw hGensNonUnit hstep in
theorem weightSubmodule_le_characterSpan (hfg : ∀ l, (weightSubmodule i μ R' l).FG) (l : ℤ) :
    weightSubmodule i μ R' l ≤ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l := by
  have h1 := weightSubmodule_le_characterSpan_sup_generatorPowerSpan ht C hν hy0 hνw Gs hGensNonUnit hstep (Gs.card * M + 1) l
  have h2 : weightSubmodule i μ R' l ≤ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l ⊔
      nonUnitsIdeal (i := i) hb hloc • weightSubmodule i μ R' l :=
    h1.trans (sup_le_sup_left (generatorPowerSpan_le_nonUnitsIdeal_smul hb ht hloc hle hM hu C hν hy0 hwe hwy hνw Gs hGensNonUnit l) _)
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (hfg l) (nonUnitsIdeal_le_jacobson (i := i) hb hloc) h2

include hν hy0 hνw hGensNonUnit in
theorem mem_span_logMonomial_of_mem_nonUnits
    (hNU : ∀ l f, f ∈ R' → ¬ Desingularization.LogRegularModels.IsUnitIn R' f → HasMuWeight i μ l f → f ∈ Submodule.span (weightZeroSubalgebra i R')
      {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b})
    (hspan : ∀ l, weightSubmodule i μ R' l ≤ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l)
    (hQR : ∀ x ∈ augmentedMonoid C.Q C.c, logMonomial C.e C.y ν x ∈ R') {f : K} (hf : f ∈ Desingularization.LogRegularModels.nonUnits (R'.comap i)) :
    i f ∈ Desingularization.LogRegularModels.spanIn (weightZeroSubalgebra i R') {h | ∃ x ∈ augmentedMonoid C.Q C.c, weightHomOfWeights we wy lam x = 0 ∧ x ≠ 0 ∧ h = logMonomial C.e C.y ν x} := by
  have hfR : i f ∈ R' := hf.1
  have hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' (i f) := fun h => hf.2 (LaurentEvaluation.isUnitIn_comap i h)
  have h1 := hNU 0 (i f) hfR hfU (hasMuWeight_zero_map i f)
  show i f ∈ Submodule.span (weightZeroSubalgebra i R') _
  refine Submodule.span_le.2 ?_ h1
  rintro z ⟨x, hx, b, hbV, rfl⟩
  have hbN := hspan _ hbV
  clear hbV
  induction hbN using Submodule.span_induction with
  | mem z' hz' =>
    obtain ⟨x', hx', hwx', rfl⟩ := hz'
    apply Submodule.subset_span
    refine ⟨x + x', add_mem_augmentedMonoid (hGensNonUnit x hx).1 hx', by rw [map_add, hwx']; ring, fun h0 => ?_,
      (logMonomial_add _ _ _ hy0 hν.2.1 _ _).symm⟩
    apply (hGensNonUnit x hx).2.2
    have e1 : logMonomial C.e C.y ν x * logMonomial C.e C.y ν x' = 1 := by
      rw [← logMonomial_add _ _ _ hy0 hν.2.1, h0, logMonomial_zero]
    have hx0 : logMonomial C.e C.y ν x ≠ 0 := fun h => by rw [h, zero_mul] at e1; exact zero_ne_one e1
    refine ⟨(hGensNonUnit x hx).2.1, hx0, ?_⟩
    rw [show (logMonomial C.e C.y ν x)⁻¹ = logMonomial C.e C.y ν x' from (eq_inv_of_mul_eq_one_right e1).symm]
    exact hQR x' hx'
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b' _ _ ha hb'' => rw [mul_add]; exact Submodule.add_mem _ ha hb''
  | smul a b' _ hb'' =>
    have e : logMonomial C.e C.y ν x * (a • b') = a • (logMonomial C.e C.y ν x * b') := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb''

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
