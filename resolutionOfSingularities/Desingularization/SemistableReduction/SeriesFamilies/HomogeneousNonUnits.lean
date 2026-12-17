import Desingularization.SemistableReduction.SeriesFamilies.WeightSubmodule
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'}

theorem components_mem_largestHomogeneousIdealIn_of_sum_mem (ht : Transcendental i.fieldRange μ) (hinv : IsMuInvariant i μ E) {p : Ideal E} {ι : Type*}
    (s : Finset ι) (w : ι → ℤ) (hw : Set.InjOn w s) (x : ι → E)
    (hx : ∀ j ∈ s, HasMuWeight i μ (w j) (x j : K')) (hsum : ∑ j ∈ s, x j ∈ largestHomogeneousIdealIn i μ E ht hinv p) :
    ∀ j ∈ s, x j ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
  classical
  intro j₀ hj₀
  let t : ℤ → E := fun m => ∑ j ∈ s with w j = m, x j
  have h1 : ∑ m ∈ s.image w, t m = ∑ j ∈ s, x j :=
    Finset.sum_fiberwise_of_maps_to (fun j hj => Finset.mem_image_of_mem w hj) x
  have hT : ∀ m ∈ s.image w, HasMuWeight i μ m (t m : K') := by
    intro m _
    simp only [t]
    push_cast
    exact hasMuWeight_sum i _ _ fun j hj => (Finset.mem_filter.1 hj).2 ▸ hx j (Finset.mem_filter.1 hj).1
  have h2 := mem_largestHomogeneousIdealIn_of_sum_mem ht hinv (s.image w) t hT (h1 ▸ hsum) (w j₀) (Finset.mem_image_of_mem w hj₀)
  have : t (w j₀) = x j₀ := by
    show ∑ j ∈ s with w j = w j₀, x j = x j₀
    refine Finset.sum_eq_single_of_mem (s := Finset.filter (fun j => w j = w j₀) s) (f := fun j => x j) j₀
      (Finset.mem_filter.2 ⟨hj₀, rfl⟩) ?_
    intro j hj hne
    exact absurd (hw (Finset.mem_filter.1 hj).1 hj₀ (Finset.mem_filter.1 hj).2) hne
  rwa [this] at h2

section
variable {k' L : Type u} [Field k'] [Field L] [Algebra k' L]
theorem add_mem_nonUnits (hb : SubalgebraSpectrumProperties k') {S : Subalgebra k' L} (hloc : IsLocalSubalgebra S) {x y : L} (hx : x ∈ Desingularization.LogRegularModels.nonUnits S)
    (hy : y ∈ Desingularization.LogRegularModels.nonUnits S) : x + y ∈ Desingularization.LogRegularModels.nonUnits S := by
  rw [← hb.nonU_add hloc]; exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)

theorem mul_mem_nonUnits (hb : SubalgebraSpectrumProperties k') {S : Subalgebra k' L} (hloc : IsLocalSubalgebra S) {r x : L} (hr : r ∈ S)
    (hx : x ∈ Desingularization.LogRegularModels.nonUnits S) : r * x ∈ Desingularization.LogRegularModels.nonUnits S := by
  rw [← hb.nonU_add hloc]; exact mul_mem_spanIn hr (Submodule.subset_span hx)

theorem neg_mem_nonUnits (hb : SubalgebraSpectrumProperties k') {S : Subalgebra k' L} (hloc : IsLocalSubalgebra S) {x : L}
    (hx : x ∈ Desingularization.LogRegularModels.nonUnits S) : -x ∈ Desingularization.LogRegularModels.nonUnits S := by
  have := mul_mem_nonUnits hb hloc (S.neg_mem S.one_mem) hx; simpa using this

theorem zero_mem_nonUnits (S : Subalgebra k' L) : (0 : L) ∈ Desingularization.LogRegularModels.nonUnits S := ⟨S.zero_mem, fun h => h.2.1 rfl⟩

theorem isUnit_of_sub_mem_nonUnits (hb : SubalgebraSpectrumProperties k') {S : Subalgebra k' L} (hloc : IsLocalSubalgebra S) {u e : L} (hu : Desingularization.LogRegularModels.IsUnitIn S u) (he : e ∈ S)
    (hue : u - e ∈ Desingularization.LogRegularModels.nonUnits S) : Desingularization.LogRegularModels.IsUnitIn S e := by
  have h1 : (u - e) * u⁻¹ ∈ Desingularization.LogRegularModels.nonUnits S := by rw [mul_comm]; exact mul_mem_nonUnits hb hloc hu.2.2 hue
  rcases hloc _ h1.1 with h | h
  · exact absurd h h1.2
  · have e2 : e = u * (1 - (u - e) * u⁻¹) := by field_simp [hu.2.1]; ring
    rw [e2]; exact isUnitIn_mul hu h
end

variable (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k) (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K'))
include hb hG ht htop hinv hR hp hpU

theorem exists_isUnit_isMuHomogeneous_mul_mem {x : K'} (hx : IsMuHomogeneous i μ x) (hxR : x ∈ R') : ∃ h ∈ E, IsMuHomogeneous i μ h ∧ Desingularization.LogRegularModels.IsUnitIn R' h ∧ h * x ∈ E := by
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R' {1} := (mem_spanIn_singleton _ _ _).2 ⟨x, hxR, (mul_one x).symm⟩
  obtain ⟨h, hE, hh, hU, hhx⟩ := hG.denom (G := muGrading i ht htop) (A := E) (R := R') (S := {1})
    (muGrading_inv_of_isMuInvariant i ht htop hinv) hR
    (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact (isHomogeneous_muGrading_iff i ht htop _).2 ⟨0, hasMuWeight_one i⟩)
    ((isHomogeneous_muGrading_iff i ht htop x).2 hx) h1
  refine ⟨h, hE, (isHomogeneous_muGrading_iff i ht htop h).1 hh, hU, ?_⟩
  obtain ⟨r, hr, hr'⟩ := (mem_spanIn_singleton _ _ _).1 hhx
  rw [hr', mul_one]; exact hr

theorem isUnit_sum_mul_pow_iff {lam : ℤ} {ν : K'} (hlam0 : lam ≠ 0) (hν : Desingularization.LogRegularModels.IsUnitIn R' ν) (hνw : HasMuWeight i μ lam ν)
    (s : Finset ℕ) (a : ℕ → K) (ha : ∀ n, a n ∈ R'.comap i) :
    Desingularization.LogRegularModels.IsUnitIn (localizationAtLargestHomogeneousIdeal ht hinv p) (∑ n ∈ s, i (a n) * ν ^ n) ↔ ∃ n ∈ s, Desingularization.LogRegularModels.IsUnitIn (R'.comap i) (a n) := by
  classical
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hloc : IsLocalSubalgebra (localizationAtLargestHomogeneousIdeal ht hinv p) := (hb.spec_iff.1 (localizationAtLargestHomogeneousIdeal_mem_spec ht hinv hp)).1
  have hle := le_localizationAtLargestHomogeneousIdeal hb ht hinv hR hp hpU
  have hterm : ∀ n : ℕ, HasMuWeight i μ (n * lam) (i (a n) * ν ^ n) := fun n => by
    have := hasMuWeight_mul i hμ (hasMuWeight_zero_map i (a n)) (hasMuWeight_pow i hμ hνw n); simpa using this
  have htR : ∀ n, i (a n) * ν ^ n ∈ R' := fun n => R'.mul_mem (ha n) (R'.pow_mem hν.1 n)
  constructor
  · intro hU
    by_contra hno
    push Not at hno
    have hmem : (∑ n ∈ s, i (a n) * ν ^ n) ∈ Desingularization.LogRegularModels.nonUnits (localizationAtLargestHomogeneousIdeal ht hinv p) := by
      rw [← hb.nonU_add hloc]
      refine Submodule.sum_mem _ fun n hn => Submodule.subset_span ?_
      refine mem_nonUnits_localization_of_isMuHomogeneous hb ht hinv hR hp hpU htop hG ⟨_, hterm n⟩ (htR n) fun h => hno n hn (LaurentEvaluation.isUnitIn_comap i ?_)
      have := isUnitIn_mul h (isUnitIn_zpow hν (-(n : ℤ)))
      rwa [mul_assoc, ← zpow_natCast, ← zpow_add₀ hν.2.1, add_neg_cancel, zpow_zero, mul_one] at this
    exact hmem.2 hU
  · rintro ⟨n₀, hn₀, hU₀⟩
    by_contra hno
    have hden : ∀ n : ℕ, ∃ h ∈ E, IsMuHomogeneous i μ h ∧ Desingularization.LogRegularModels.IsUnitIn R' h ∧ h * (i (a n) * ν ^ n) ∈ E := fun n =>
      exists_isUnit_isMuHomogeneous_mul_mem hb hG ht htop hinv hR hp hpU ⟨_, hterm n⟩ (htR n)
    choose D hDE hDh hDU hDx using hden
    choose wD hwD using hDh
    set Δ := ∏ n ∈ s, D n with hΔ
    have hΔU : Desingularization.LogRegularModels.IsUnitIn R' Δ := isUnitIn_prod s D fun n _ => hDU n
    have hΔw : HasMuWeight i μ (∑ n ∈ s, wD n) Δ := hasMuWeight_prod i hμ s wD D fun n _ => hwD n
    have hxE : ∀ j : s, i (a j) * ν ^ (j : ℕ) * Δ ∈ E := fun j => by
      rw [hΔ, ← Finset.mul_prod_erase s D j.2, ← mul_assoc, mul_comm _ (D j)]
      exact E.mul_mem (hDx j) (Subalgebra.prod_mem _ fun m _ => hDE m)
    let x : s → E := fun j => ⟨_, hxE j⟩
    let w : s → ℤ := fun j => (j : ℕ) * lam + ∑ n ∈ s, wD n
    have hw : Set.InjOn w (Finset.univ : Finset s) := by
      intro j₁ _ j₂ _ h
      have : ((j₁ : ℕ) : ℤ) * lam = ((j₂ : ℕ) : ℤ) * lam := by simpa [w] using h
      exact Subtype.ext (by exact_mod_cast mul_right_cancel₀ hlam0 this)
    have hsumE : ((∑ j : s, x j : E) : K') = (∑ n ∈ s, i (a n) * ν ^ n) * Δ := by
      push_cast [x]
      rw [Finset.sum_mul]
      exact Finset.sum_coe_sort s (fun n => i (a n) * ν ^ n * Δ)
    have hps : ∑ j : s, x j ∈ largestHomogeneousIdealIn i μ E ht hinv p := by
      by_contra h
      have hU := (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp _).2 h
      rw [hsumE] at hU
      have := isUnitIn_mul hU (isUnitIn_inv (LaurentEvaluation.isUnitIn_of_le hle hΔU))
      rw [mul_assoc, mul_inv_cancel₀ hΔU.2.1, mul_one] at this
      exact hno this
    have h1 := components_mem_largestHomogeneousIdealIn_of_sum_mem ht hinv Finset.univ w hw x
      (fun j _ => hasMuWeight_mul i hμ (hterm j) hΔw) hps ⟨n₀, hn₀⟩ (Finset.mem_univ _)
    apply (isUnit_coe_iff_not_mem_largestHomogeneousIdealIn ht hinv hp _).1 _ h1
    have hia : Desingularization.LogRegularModels.IsUnitIn R' (i (a n₀)) := ⟨hU₀.1, (map_ne_zero i).2 hU₀.2.1, by rw [← map_inv₀]; exact hU₀.2.2⟩
    exact LaurentEvaluation.isUnitIn_of_le hle (isUnitIn_mul (isUnitIn_mul hia (by simpa using isUnitIn_zpow hν (n₀ : ℤ))) hΔU)

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
