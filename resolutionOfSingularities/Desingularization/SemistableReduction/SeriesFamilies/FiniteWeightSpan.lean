import Desingularization.SemistableReduction.SeriesFamilies.HomogeneousGenerators
namespace Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem normalizedPow_eq (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (t : ι) :
    normalizedPow h d (μ ^ M * i c) M t = i (η t ^ M * c ^ (-d t)) := by
  simp only [normalizedPow]
  rw [hh t]
  exact map_mul_pow_pow_mul_zpow_eq i hμ _ _ _ _

theorem normalizedPow_mem {h : ι → K'} {d : ι → ℤ} {E : Subalgebra k K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : Desingularization.LogRegularModels.IsUnitIn E u) (M : ℕ) (t : ι) : normalizedPow h d u M t ∈ E :=
  E.mul_mem (E.pow_mem (hE t) _) (zpow_mem_of_isUnitIn hu _)

theorem fg_comap (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {E : Subalgebra k K'} (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) : (E.comap i).FG := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  let S : Set K' := weightGenerators h d (μ ^ M * i c) M 0 ∪ Set.range (normalizedPow h d (μ ^ M * i c) M)
  have hSr : S ⊆ Set.range i := by
    rintro z (hz | ⟨t, rfl⟩)
    · obtain ⟨g, rfl⟩ := exists_eq_map_mul_pow_of_mem_weightGenerators i hμ hh M c 0 hz
      exact ⟨g, by simp⟩
    · exact ⟨_, (normalizedPow_eq i hμ hh M c t).symm⟩
  have hSE : S ⊆ E := by
    rintro z (hz | ⟨t, rfl⟩)
    · exact weightGenerators_subset hhE hu M 0 hz
    · exact normalizedPow_mem hhE hu M t
  rw [Subalgebra.fg_def]
  refine ⟨i ⁻¹' S, ((weightGenerators_finite _ _ _ _ _).union (Set.finite_range _)).preimage i.injective.injOn,
    le_antisymm (Algebra.adjoin_le fun x hx => hSE hx) ?_⟩
  intro x hx
  have hx' : i x ∈ E := hx
  have h1 : i x * μ ^ (0 : ℤ) ∈ Algebra.adjoin k (Set.range h) := by
    rw [hE, zpow_zero, mul_one]
    exact hx'
  have h2 := mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 0 x h1 (Algebra.adjoin k S)
    (fun t => Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩))
  rw [zpow_zero, mul_one] at h2
  have h3 : i x ∈ Algebra.adjoin k S :=
    mem_of_mem_span_of_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) h2
  rw [← Set.image_preimage_eq_of_subset hSr, ← AlgHom.map_adjoin] at h3
  obtain ⟨x', hx'', hxx⟩ := Subalgebra.mem_map.1 h3
  rw [← i.injective hxx]
  exact hx''

theorem exists_finite_weight_span_eq (hb : SubalgebraSpectrumProperties k) (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0)
    (ht : Transcendental i.fieldRange μ) {E : Subalgebra k K'} (hinv : IsMuInvariant i μ E)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (l : ℤ) :
    ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasMuWeight i μ l f) ∧
      ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.spanIn R' {f | f ∈ R' ∧ HasMuWeight i μ l f} = Desingularization.LogRegularModels.spanIn R' S := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  refine ⟨weightGenerators h d (μ ^ M * i c) M l, weightGenerators_finite _ _ _ _ _, weightGenerators_subset hhE hu M l,
    fun f hf => exists_eq_map_mul_pow_of_mem_weightGenerators i hμ hh M c l hf, fun R' hR => ?_⟩
  obtain ⟨-, hle, -⟩ := hb.spec_iff.1 hR
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨hfR, F, rfl⟩
    obtain ⟨D, -, h2, h3⟩ := exists_unit_denominator_of_mem_spec hb i μ ht hinv hM hu hR l F hfR
    have h4 : i (F * D) * μ ^ l ∈ Algebra.adjoin k (Set.range h) := by
      rw [hE, map_mul, show i F * i D * μ ^ l = i F * μ ^ l * i D by ring]
      exact h2
    have h5 := mem_span_of_le hle (mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 l (F * D) h4 E
      (fun t => normalizedPow_mem hhE hu M t))
    have e : i F * μ ^ l = (⟨(i D)⁻¹, h3.2.2⟩ : R') • (i (F * D) * μ ^ l) := by
      rw [Subalgebra.smul_def, map_mul]
      calc i F * μ ^ l = i F * μ ^ l * (i D * (i D)⁻¹) := by rw [mul_inv_cancel₀ h3.2.1, mul_one]
        _ = _ := by simp only; ring
    rw [e]
    exact Submodule.smul_mem _ _ h5
  · exact Submodule.span_mono fun z hz => ⟨hle (weightGenerators_subset hhE hu M l hz), exists_eq_map_mul_pow_of_mem_weightGenerators i hμ hh M c l hz⟩

end Desingularization.SemistableReduction.BallFamilies.LaurentEvaluation
