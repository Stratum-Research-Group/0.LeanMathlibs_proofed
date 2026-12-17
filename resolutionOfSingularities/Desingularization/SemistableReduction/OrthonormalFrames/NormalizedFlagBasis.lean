import Desingularization.SemistableReduction.OrthonormalFrames.InducedReductionMap
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.SemistableReduction.AnalyticFrames.LiftCoefficientApproximation Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {K : Type u} [Field K] {ι' : Type} [Fintype ι'] {V : Type u} [AddCommGroup V] [Module K V]

lemma exists_coeffs_eq_sum_of_mem_span_image (v : ι' → V) (S : Set ι') {f : V} (hf : f ∈ Submodule.span K (v '' S)) :
    ∃ c : ι' → K, (∀ j ∉ S, c j = 0) ∧ f = ∑ j, c j • v j := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hf
  refine ⟨l, fun j hj => ?_, ?_⟩
  · by_contra h
    exact hj (hl (Finsupp.mem_support_iff.2 h))
  · rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (by intro i; simp)

lemma sum_smul_mem_span_image (v : ι' → V) (S : Set ι') (c : ι' → K) (hc : ∀ j ∉ S, c j = 0) :
    ∑ j, c j • v j ∈ Submodule.span K (v '' S) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [hc j hj, zero_smul]
    exact Submodule.zero_mem _

end

section
variable {m : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_orthogonal_basis_of_isBounded (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) {M : ℕ} (e : Fin M → MvPowerSeries (Fin m) Q)
    (he : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (e a)) :
    ∃ F : Fin M → MvPowerSeries (Fin m) Q,
      Submodule.span Q (Set.range F) = Submodule.span Q (Set.range e) ∧
      (∀ i, F i - e i ∈ Submodule.span Q (e '' {j | j < i})) ∧
      (∀ i, Submodule.span Q (F '' {j | j < i}) = Submodule.span Q (e '' {j | j < i})) ∧
      (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) ∧
      ∀ (c : Fin M → Q) (i : Fin M), ‖c i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ j, c j • F j) := by
  set W := boundedSubmodule (Fin m) Q
  let e' : Fin M → W := fun a => ⟨e a, he a⟩
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_orthogonal_basis_of_isUltrametric hsph (isUltrametricNorm_supNorm_boundedSubmodule (σ := Fin m) (E := Q)) M e'
  have himg : ∀ (g : Fin M → W) (S : Set (Fin M)),
      Submodule.span Q ((fun a => (g a : MvPowerSeries (Fin m) Q)) '' S) =
        (Submodule.span Q (g '' S)).map W.subtype := by
    intro g S
    rw [Submodule.map_span, Set.image_image]; rfl
  have hrng : ∀ (g : Fin M → W), Submodule.span Q (Set.range fun a => (g a : MvPowerSeries (Fin m) Q)) =
      (Submodule.span Q (Set.range g)).map W.subtype := by
    intro g; rw [Submodule.map_span, ← Set.range_comp]; rfl
  refine ⟨fun a => f a, ?_, fun i => ?_, fun i => ?_, fun i => (f i).2, fun c i => ?_⟩
  · have := hrng f; rw [h1] at this; rw [this, ← hrng e']
  · have := h2 i
    have h' : ((f i - e' i : W) : MvPowerSeries (Fin m) Q) ∈ (Submodule.span Q (e' '' {j | j < i})).map W.subtype :=
      ⟨_, this, rfl⟩
    rw [← himg e'] at h'; exact h'
  · rw [himg f, himg e']; unfold spanInitialSegment at h3; rw [h3 i]
  · have := h4 c i
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  {M : ℕ} (hfam : Fin M → L)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Q, ‖x‖ = r)

structure NormalizedFlagBasis (ex : L →+* MvPowerSeries (Fin m) Q) (hfam : Fin M → L) where
  F : Fin M → MvPowerSeries (Fin m) Q
  lam : Fin M → Q
  span_eq : Submodule.span Q (Set.range F) = Submodule.span Q (Set.range fun a => ex (hfam a))
  flag : ∀ i, F i - ex (hfam i) ∈ Submodule.span Q ((fun a => ex (hfam a)) '' {j | j < i})
  fl_eq : ∀ i, Submodule.span Q (F '' {j | j < i}) = Submodule.span Q ((fun a => ex (hfam a)) '' {j | j < i})
  bdd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)
  orth : ∀ (c : Fin M → Q) (i : Fin M), ‖c i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ j, c j • F j)
  lam_norm : ∀ i, ‖lam i‖ = (Desingularization.NonarchimedeanAnalysis.supNorm (F i))⁻¹

include hsph honto hr in
theorem normalizedFlagBasis_nonempty : Nonempty (NormalizedFlagBasis ex hfam) := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := exists_orthogonal_basis_of_isBounded hsph (fun a => ex (hfam a))
    (fun a => isBdd_of_isRestr (hr _))
  have hl : ∀ i, ∃ x : Q, ‖x‖ = (Desingularization.NonarchimedeanAnalysis.supNorm (F i))⁻¹ := fun i => honto _ (inv_nonneg.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
  choose lam hlam using hl
  exact ⟨⟨F, lam, h1, h2, h3, h4, h5, hlam⟩⟩

variable {hfam} (Fb : NormalizedFlagBasis ex hfam)

noncomputable def NormalizedFlagBasis.normalizedMember (i : Fin M) : MvPowerSeries (Fin m) Q := Fb.lam i • Fb.F i

noncomputable def NormalizedFlagBasis.reductionNormalized (i : Fin M) : ResiduePolynomialRing m Q := reduction (Fb.normalizedMember i)

include hr in
lemma isCombinationOfImages_and_isRestricted_of_mem_span {f : MvPowerSeries (Fin m) Q}
    (hf : f ∈ Submodule.span Q (Set.range fun a => ex (hfam a))) : IsCombinationOfImages ex f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  have : f ∈ Submodule.span Q ((fun a => ex (hfam a)) '' Set.univ) := by rwa [Set.image_univ]
  obtain ⟨c, -, rfl⟩ := exists_coeffs_eq_sum_of_mem_span_image _ _ this
  exact ⟨⟨M, c, hfam, rfl⟩, isRestricted_sum_smul hr c hfam⟩

include hr in
lemma NormalizedFlagBasis.isCombinationOfImages_vectors (i : Fin M) : IsCombinationOfImages ex (Fb.F i) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (Fb.F i) :=
  isCombinationOfImages_and_isRestricted_of_mem_span hr (by rw [← Fb.span_eq]; exact Submodule.subset_span ⟨i, rfl⟩)

include hr in
lemma NormalizedFlagBasis.isCombinationOfImages_normalizedMember (i : Fin M) : IsCombinationOfImages ex (Fb.normalizedMember i) ∧ Fb.normalizedMember i ∈ integralRestrictedSubring (Fin m) Q := by
  refine ⟨(Fb.isCombinationOfImages_vectors hr i).1.smul hr _, mem_integralRestrictedSubring_of_supNorm_le_one (isRestricted_smul _ (Fb.isCombinationOfImages_vectors hr i).2) ?_⟩
  rw [NormalizedFlagBasis.normalizedMember, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (Fb.bdd i), Fb.lam_norm]
  by_cases h0 : Desingularization.NonarchimedeanAnalysis.supNorm (Fb.F i) = 0
  · rw [h0]; simp
  · rw [inv_mul_cancel₀ h0]

include hr in
lemma NormalizedFlagBasis.supNorm_normalizedMember {i : Fin M} (h0 : Fb.F i ≠ 0) : Desingularization.NonarchimedeanAnalysis.supNorm (Fb.normalizedMember i) = 1 := by
  rw [NormalizedFlagBasis.normalizedMember, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (Fb.bdd i), Fb.lam_norm, inv_mul_cancel₀ ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd i) h0).ne')]

include hr in
theorem NormalizedFlagBasis.reduction_mem_span_reductionNormalized (S : Set (Fin M)) {f : MvPowerSeries (Fin m) Q}
    (hf : f ∈ Submodule.span Q (Fb.F '' S)) (h1 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) :
    reduction f ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reductionNormalized '' S) := by
  obtain ⟨c, hc, rfl⟩ := exists_coeffs_eq_sum_of_mem_span_image Fb.F S hf
  have hterm : ∀ j, c j • Fb.F j ∈ integralRestrictedSubring (Fin m) Q ∧
      reduction (c j • Fb.F j) ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reductionNormalized '' S) := by
    intro j
    by_cases hF : Fb.F j = 0
    · rw [hF, smul_zero, reduction_zero]; exact ⟨(integralRestrictedSubring _ Q).zero_mem, Submodule.zero_mem _⟩
    have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd j) hF
    have hlam : Fb.lam j ≠ 0 := by
      intro h; have := Fb.lam_norm j; rw [h, norm_zero] at this
      exact (inv_pos.2 hpos).ne' this.symm
    have he : c j • Fb.F j = (c j * (Fb.lam j)⁻¹) • Fb.normalizedMember j := by
      rw [NormalizedFlagBasis.normalizedMember, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    have hn : ‖c j * (Fb.lam j)⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Fb.lam_norm, inv_inv]; exact (Fb.orth c j).trans h1
    rw [he]
    refine ⟨smul_mem_integralRestrictedSubring hn (Fb.isCombinationOfImages_normalizedMember hr j).2, ?_⟩
    rw [reduction_smul hn (Fb.isCombinationOfImages_normalizedMember hr j).2, MvPolynomial.C_mul']
    by_cases hj : j ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hc j hj, zero_mul, residueOrZero_zero, zero_smul]; exact Submodule.zero_mem _
  rw [reduction_sum _ _ fun j _ => (hterm j).1]
  exact Submodule.sum_mem _ fun j _ => (hterm j).2

include hr in
theorem NormalizedFlagBasis.adjoin_reductionNormalized_eq_top (hXs : ∀ l, (X l : MvPowerSeries (Fin m) Q) ∈
      Submodule.span Q (Set.range fun a => ex (hfam a))) :
    Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range Fb.reductionNormalized) = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  have h1 : (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Fb.F '' Set.univ) := by
    rw [Set.image_univ, Fb.span_eq]; exact hXs l
  have h2 := Fb.reduction_mem_span_reductionNormalized hr Set.univ h1 (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X])
  rw [reduction_X, Set.image_univ] at h2
  exact Algebra.span_le_adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) _ h2

end

end Desingularization.SemistableReduction.AffinoidFrames.RestrictedSubrings
