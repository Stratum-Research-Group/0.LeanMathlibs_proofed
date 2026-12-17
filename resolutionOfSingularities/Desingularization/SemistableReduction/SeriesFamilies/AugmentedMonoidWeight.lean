import Desingularization.SemistableReduction.SeriesFamilies.TranscendenceDegreeOne
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies.ExistsHomogeneousLogCoord Desingularization.SemistableReduction.Cubes
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem algebraicIndependent_of_fin_cast {r c d r' c' d' : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (W : Fin d → K')
    (e' : Fin r' → K'ˣ) (y' : Fin c' → K') (W' : Fin d' → K') (hr : r' = r) (hc : c' = c) (hd : d' = d)
    (he : ∀ a, e' a = e (Fin.cast hr a)) (hy : ∀ a, y' a = y (Fin.cast hc a)) (hW : ∀ a, W' a = W (Fin.cast hd a))
    (h : AlgebraicIndependent k (Sum.elim (fun j => (e' j : K')) (Sum.elim y' W'))) :
    AlgebraicIndependent k (Sum.elim (fun j => (e j : K')) (Sum.elim y W)) := by
  subst hr hc hd
  have h1 : e' = e := funext fun a => by rw [he]; rfl
  have h2 : y' = y := funext fun a => by rw [hy]; rfl
  have h3 : W' = W := funext fun a => by rw [hW]; rfl
  subst h1 h2 h3
  exact h

variable {i : K →ₐ[k] K'} {μ : K'} {E : Subalgebra k K'} (hb : SubalgebraSpectrumProperties k) (hG : GradingProperties k)
  (ht : Transcendental i.fieldRange μ)
  (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤) (hinv : IsMuInvariant i μ E)
  {R' : Subalgebra k K'} (hR : R' ∈ Desingularization.LogRegularModels.spec E) {p : Ideal E} (hp : p.IsPrime)
  (hpU : ∀ a : E, a ∈ p ↔ ¬ Desingularization.LogRegularModels.IsUnitIn R' (a : K')) (hE : Desingularization.LogRegularModels.IsAffineChart E) {g : K} (hg : i g ∈ E)
  (C : Desingularization.LogRegularModels.LogCoordinates (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)))

include hb hG htop hR hp hpU hE hg in
theorem radical_eq_radical_laurentMonomial (hMonoidMonomialsAreMonomial : LogCharts.MonoidMonomialsAreMonomial k) (hey : ∀ j, IsMuHomogeneous i μ (C.e j : K')) {a₀ : Fin C.r → ℤ} (ha₀ : a₀ ∈ C.Q)
    (hrad : Desingularization.LogRegularModels.radical (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)) = Desingularization.LogRegularModels.radical (localizationAtLargestHomogeneousIdeal ht hinv p) {LogCharts.laurentMonomial C.e a₀}) :
    Desingularization.LogRegularModels.radical R' {i g} = Desingularization.LogRegularModels.radical R' {LogCharts.laurentMonomial C.e a₀} := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hgRs : i g ∈ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAt E _ hg
  have hmRs := (laurentMonomial_mem_and_mem_nonUnits_iff ht hinv hp hE hg C hMonoidMonomialsAreMonomial ha₀).1
  have hmh := laurentMonomial_isMuHomogeneous ht hinv C hey a₀
  have hgh : IsMuHomogeneous i μ (i g) := ⟨0, hasMuWeight_zero_map i g⟩
  apply Set.Subset.antisymm
  · have h1 : i g ∈ Desingularization.LogRegularModels.radical (localizationAtLargestHomogeneousIdeal ht hinv p) (principalIdeal (i g) (localizationAtLargestHomogeneousIdeal ht hinv p)) :=
      ⟨hgRs, 1, by rw [pow_one]; exact subset_spanIn _ _ (subset_spanIn _ _ rfl)⟩
    rw [hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have := mem_span_of_isMuHomogeneous_of_mem_span_localization hb ht hinv hR hp hpU htop hG (S := {LogCharts.laurentMonomial C.e a₀})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hmh)
      (by obtain ⟨l, hl⟩ := hgh; exact ⟨N * l, hasMuWeight_pow i hμ hl N⟩) hN
    exact radical_subset_of_pow_mem_spanIn R' N this
  · have h1 : LogCharts.laurentMonomial C.e a₀ ∈ Desingularization.LogRegularModels.radical (localizationAtLargestHomogeneousIdeal ht hinv p) {LogCharts.laurentMonomial C.e a₀} :=
      ⟨hmRs, 1, by rw [pow_one]; exact subset_spanIn _ _ rfl⟩
    rw [← hrad] at h1
    obtain ⟨-, N, hN⟩ := h1
    have hN' : LogCharts.laurentMonomial C.e a₀ ^ N ∈ Desingularization.LogRegularModels.spanIn (localizationAtLargestHomogeneousIdeal ht hinv p) {i g} :=
      spanIn_subset_spanIn_of_subset (fun x hx => hx) hN
    have := mem_span_of_isMuHomogeneous_of_mem_span_localization hb ht hinv hR hp hpU htop hG (S := {i g})
      (fun f hf => by rw [Set.mem_singleton_iff.1 hf]; exact hgh)
      (by obtain ⟨l, hl⟩ := hmh; exact ⟨N * l, hasMuWeight_pow i hμ hl N⟩) hN'
    exact radical_subset_of_pow_mem_spanIn R' N this

include hb hG htop hR hp hpU hE hg in
theorem exists_mem_augmentedMonoid_weight_eq_one (hMonomialDivUnitTimesMonomial : LogCharts.MonomialDivisorUnitTimesMonomial k) (hμE : μ ∈ E) (hgμ : i g ∈ Desingularization.LogRegularModels.radical E {μ}) {lam : ℤ}
    (hL : ∀ a w, Desingularization.LogRegularModels.IsUnitIn R' a → HasMuWeight i μ w a → ∃ n : ℤ, w = n * lam) {we : Fin C.r → ℤ}
    (hwe : ∀ j, HasMuWeight i μ (we j) (C.e j : K')) (wy : Fin C.c → ℤ) :
    ∃ m₁ : ExponentLattice C.r C.c, m₁ ∈ augmentedMonoid C.Q C.c ∧ m₁.2.1 = 0 ∧ weightHomOfWeights we wy lam m₁ = 1 := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  have hμRs : μ ∈ localizationAtLargestHomogeneousIdeal ht hinv p := le_localizationAt E _ hμE
  have hMono : μ ∈ Desingularization.LogRegularModels.monomials (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) := by
    refine ⟨hμRs, hμ, ?_⟩
    intro f hf
    obtain ⟨r, hr, rfl⟩ := (mem_spanIn_singleton _ _ _).1 hf
    obtain ⟨-, n, hn⟩ := hgμ
    obtain ⟨s, hs, hsμ⟩ := (mem_spanIn_singleton _ _ _).1 hn
    refine ⟨(localizationAtLargestHomogeneousIdeal ht hinv p).mul_mem hr (le_localizationAt E _ hg), n, (mem_spanIn_singleton _ _ _).2
      ⟨r ^ n * s, (localizationAtLargestHomogeneousIdeal ht hinv p).mul_mem ((localizationAtLargestHomogeneousIdeal ht hinv p).pow_mem hr n) (le_localizationAt E _ hs), ?_⟩⟩
    rw [mul_pow, hsμ]; ring
  obtain ⟨a, haQ, hU⟩ := hMonomialDivUnitTimesMonomial K' (principalIdeal (i g)) (localizationAtLargestHomogeneousIdeal ht hinv p) (isPoint_localizationAtLargestHomogeneousIdeal ht hinv hp hE) C μ hMono
  have hwm : HasMuWeight i μ (∑ j, a j * we j) (LogCharts.laurentMonomial C.e a) := by
    rw [laurentMonomial_eq_prod]; exact hasMuWeight_prod i hμ _ _ _ fun j _ => hasMuWeight_zpow i hμ (hwe j) (a j)
  have hw : HasMuWeight i μ (1 + -(∑ j, a j * we j)) (μ / LogCharts.laurentMonomial C.e a) := by
    rw [div_eq_mul_inv]; exact hasMuWeight_mul i hμ ⟨1, by simp⟩ (hasMuWeight_inv i hwm)
  have hU' := isUnit_of_isMuHomogeneous_of_isUnit_localization hb ht hinv hR hp hpU htop hG ⟨_, hw⟩ hU
  obtain ⟨n, hn⟩ := hL _ _ hU' hw
  refine ⟨(a, 0, n), ⟨haQ, fun _ => le_refl _⟩, rfl, ?_⟩
  simp only [weightHomOfWeights_apply]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  linarith

end Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates
