import Desingularization.SemistableReduction.SeriesFamilies.NonUnitsIdeal
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

def characterSpan {r c : ℕ} (R' : Subalgebra k K') (Q : AddSubmonoid (Fin r → ℤ)) (χ : ExponentLattice r c → K') (wt : ExponentLattice r c →+ ℤ)
    (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {h | ∃ x ∈ augmentedMonoid Q c, wt x = l ∧ h = χ x}

variable {E : Subalgebra k K'} (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p))) (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k)
  {lam : ℤ} {ν : K'} (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hy0 : ∀ j, C.y j ≠ 0)
  {we : Fin C.r → ℤ} {wy : Fin C.c → ℤ} (hwe : ∀ j, HasMuWeight i μ (we j) (C.e j : K'))
  (hwy : ∀ j, HasMuWeight i μ (wy j) (C.y j)) (hνw : HasMuWeight i μ lam ν)

include hp hE hg hMonoidMonomialsAreMonomial in
theorem exists_finset_nonUnits_subset_span_logMonomial : ∃ Gs : Finset (ExponentLattice C.r C.c), (∀ x ∈ Gs, x ∈ augmentedMonoid C.Q C.c ∧ (x.1 ≠ 0 ∨ x.2.1 ≠ 0)) ∧
    Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) (logMonomial C.e C.y ν '' ↑Gs) := by
  classical
  obtain ⟨T, hT, -⟩ := C.fg.exists_minimal_closure_eq
  set Gs := (T.filter (· ≠ 0)).image (fun t => ((t, 0, 0) : ExponentLattice C.r C.c)) ∪
    Finset.univ.image (fun j => ((0, Pi.single j 1, 0) : ExponentLattice C.r C.c)) with hGs
  refine ⟨Gs, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · obtain ⟨t, ht', rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨htT, ht0⟩ := Finset.mem_filter.1 ht'
      exact ⟨⟨hT ▸ AddSubmonoid.subset_closure htT, fun _ => le_refl _⟩, Or.inl ht0⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨⟨C.Q.zero_mem, fun j' => ?_⟩, Or.inr ?_⟩
      · by_cases h : j' = j
        · subst h; simp
        · simp [h]
      · intro h; have := congrFun h j; simp at this
  · rw [C.maxl]
    apply spanIn_subset_spanIn_of_subset
    rintro f (⟨a, haQ, ha0, rfl⟩ | ⟨j, rfl⟩)
    · have key : ∀ b (hbm : b ∈ AddSubmonoid.closure (T : Set (Fin C.r → ℤ))),
          b = 0 ∨ LogCharts.laurentMonomial C.e b ∈ Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) (logMonomial C.e C.y ν '' ↑Gs) := by
        intro b hbm
        induction hbm using AddSubmonoid.closure_induction with
        | mem t htT =>
          by_cases h : t = 0
          · exact Or.inl h
          · refine Or.inr (subset_spanIn _ _ ⟨(t, 0, 0), ?_, logMonomial_eq_laurentMonomial _ _ _ t⟩)
            exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨htT, h⟩))
        | zero => exact Or.inl rfl
        | add x y hx hy ihx ihy =>
          rcases ihx with rfl | hx'
          · simpa using ihy
          · right
            rw [laurentMonomial_add, mul_comm]
            exact mul_mem_spanIn (laurentMonomial_mem_and_mem_nonUnits_iff ht hinv hp hE hg C hMonoidMonomialsAreMonomial (hT ▸ hy)).1 hx'
      rcases key a (hT ▸ haQ) with h | h
      · exact absurd h ha0
      · exact h
    · refine subset_spanIn _ _ ⟨(0, Pi.single j 1, 0), ?_, logMonomial_single _ _ _ j⟩
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

include hν hνw in
theorem mem_characterSpan_of_isUnit (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasMuWeight i μ w a → ∃ n : ℤ, w = n * lam) {f : K'} {l : ℤ}
    (hfU : Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasMuWeight i μ l f) : f ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  obtain ⟨n, hn, hA, he⟩ := unit_eq_weightZero_mul_zpow hμ hν hνw hL hfU hf
  rw [he]
  have h1 : ν ^ n ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l :=
    Submodule.subset_span ⟨(0, 0, n), ⟨C.Q.zero_mem, fun _ => le_refl _⟩, by simp [weightHomOfWeights_apply, hn],
      (logMonomial_eq_zpow _ _ _ n).symm⟩
  have := Submodule.smul_mem _ (⟨_, hA⟩ : weightZeroSubalgebra i R') h1
  rwa [Subalgebra.smul_def] at this

include hb hG htop hR hpU hp hν hwe hwy hνw in
theorem mem_span_of_not_isUnit_of_hasMuWeight {Gs : Finset (ExponentLattice C.r C.c)}
    (hGs : Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) ⊆ Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) (logMonomial C.e C.y ν '' ↑Gs))
    {f : K'} {l : ℤ} (hfR : f ∈ R') (hfU : ¬ Desingularization.LogRegularModels.IsUnitIn R' f) (hf : HasMuWeight i μ l f) :
    f ∈ Submodule.span (weightZeroSubalgebra i R') {z | ∃ x ∈ Gs, ∃ b ∈ weightSubmodule i μ R' (l - weightHomOfWeights we wy lam x), z = logMonomial C.e C.y ν x * b} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have h1 := mem_nonUnits_localization_of_isMuHomogeneous hb ht hinv hR hp hpU htop hG ⟨l, hf⟩ hfR hfU
  have h2 := hGs h1
  have hS : ∀ s ∈ logMonomial C.e C.y ν '' ↑Gs, IsMuHomogeneous i μ s := by
    rintro _ ⟨x, -, rfl⟩; exact ⟨_, logMonomial_hasMuWeight _ _ _ hμ hwe hwy hνw x⟩
  have h3 := mem_span_of_isMuHomogeneous_of_mem_span_localization hb ht hinv hR hp hpU htop hG hS ⟨l, hf⟩ h2
  have h4 := mem_span_weightZeroSubalgebra_of_mem_span hb hG ht htop hinv hR hS hf h3
  refine Submodule.span_le.2 ?_ h4
  rintro z ⟨s, ⟨x, hx, rfl⟩, a, ha, hah, hz, rfl⟩
  by_cases h0 : a * logMonomial C.e C.y ν x = 0
  · rw [h0]; exact Submodule.zero_mem _
  · have hw := hasMuWeight_sub_of_mul i ht (by rwa [mul_comm]) (logMonomial_hasMuWeight _ _ _ hμ hwe hwy hνw x) (by rwa [mul_comm]) hah
    exact Submodule.subset_span ⟨x, hx, a, ⟨ha, hw⟩, mul_comm _ _⟩

include hν hy0 hνw in
theorem logMonomial_mul_mem_characterSpan {y : ExponentLattice C.r C.c} (hy : y ∈ augmentedMonoid C.Q C.c) {l : ℤ} {b : K'}
    (hb' : b ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) l) :
    logMonomial C.e C.y ν y * b ∈ characterSpan (i := i) R' C.Q (logMonomial C.e C.y ν) (weightHomOfWeights we wy lam) (l + weightHomOfWeights we wy lam y) := by
  induction hb' using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, hxl, rfl⟩ := hz
    refine Submodule.subset_span ⟨y + x, add_mem_augmentedMonoid hy hx, by rw [map_add, hxl, add_comm], ?_⟩
    rw [logMonomial_add _ _ _ hy0 hν.2.1]
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have e : logMonomial C.e C.y ν y * (a • b) = a • (logMonomial C.e C.y ν y * b) := by
      simp only [Subalgebra.smul_def, smul_eq_mul]; ring
    rw [e]; exact Submodule.smul_mem _ a hb

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
