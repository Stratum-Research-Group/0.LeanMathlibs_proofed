import Desingularization.SemistableReduction.PolydiscInvariance.InverseSubstitution
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.BallFamilies.FlattenSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [Algebra k Ω]

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {σ : Type}

structure IsAdmissibleInvolution (η : Desingularization.LogRegularModels.SeminormPoint k K) (φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K) : Prop where
  invol : ∀ F, φ (φ F) = F
  bnd : ∀ F t, 0 ≤ t → (∀ e, η.v (coeff e F) ≤ t) → ∀ d, η.v (coeff d (φ F)) ≤ t
  alg : ∀ x ∈ polynomialGenerators k K σ, IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra k K) σ) (φ x)

variable {φ : MvPowerSeries σ K →ₐ[k] MvPowerSeries σ K}

theorem IsAdmissibleInvolution.inj (hg : IsAdmissibleInvolution η φ) : Function.Injective φ :=
  Function.LeftInverse.injective hg.invol

theorem map_mem_boundedAlgebraicSeries (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) : φ F ∈ boundedAlgebraicSeries η σ := by
  obtain ⟨⟨t, hb⟩, G, hG0, hGc, hGe⟩ := hF
  have ht : ∀ e, η.v (coeff e F) ≤ t := fun e => by
    have := hb.2 e
    rwa [radiusPow_one, mul_one] at this
  have ht0 : 0 ≤ t := (η.nonneg _).trans (ht 0)
  refine mem_boundedAlgebraicSeries_of_isBoundedOnPolydisc (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩
    (isAlgebraic_map_of_isAlgebraic_generators φ hg.inj hg.alg (isAlgebraic_of_eval_eq_zero _ hG0 hGc hGe))
  rw [radiusPow_one, mul_one]
  exact hg.bnd F t ht0 ht d

theorem map_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) : φ F ∈ boundedAlgebraicSeriesAlgebra η σ := by
  have h : boundedAlgebraicSeriesAlgebra η σ ≤ (boundedAlgebraicSeriesAlgebra η σ).comap φ :=
    Algebra.adjoin_le fun x hx => Algebra.subset_adjoin (map_mem_boundedAlgebraicSeries hR hg hx)
  exact h hF

theorem gaussNorm_map_eq {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hg : IsAdmissibleInvolution η φ) {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ) :
    gaussNorm η (φ F) = gaussNorm η F := by
  have hR : η.R = ⊤ := hP.1
  have h1 : ∀ G ∈ boundedAlgebraicSeriesAlgebra η σ, gaussNorm η (φ G) ≤ gaussNorm η G := fun G hG =>
    gaussNorm_le fun d => hg.bnd G (gaussNorm η G) (Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries.gaussNorm_nonneg G) (Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries.le_gaussNorm (boundedCoeffs_of_mem hP hG)) d
  refine le_antisymm (h1 F hF) ?_
  have h2 := h1 (φ F) (map_mem_boundedAlgebraicSeriesAlgebra hR hg hF)
  rwa [hg.invol] at h2

noncomputable def onBoundedSeries (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) : boundedAlgebraicSeriesAlgebra η σ →ₐ[k] boundedAlgebraicSeriesAlgebra η σ :=
  (φ.comp (boundedAlgebraicSeriesAlgebra η σ).val).codRestrict (boundedAlgebraicSeriesAlgebra η σ) (fun F => map_mem_boundedAlgebraicSeriesAlgebra hR hg F.2)

theorem coe_onBoundedSeries (hR : η.R = ⊤) (hg : IsAdmissibleInvolution η φ) (F : boundedAlgebraicSeriesAlgebra η σ) : (onBoundedSeries hR hg F : MvPowerSeries σ K) = φ F.1 := rfl
end

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} {P : K →ₐ[k] Ω} {R₀ S : Subalgebra k K} {p : LocalPresentation k K}

theorem one_add_C_mul_X_mem_polynomialSubalgebra (i : Fin p.N) : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
  add_mem (one_mem _) (mul_mem (Algebra.subset_adjoin (Or.inl ⟨p.T, trivial, rfl⟩))
    (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)))

theorem neg_X_mem_polynomialSubalgebra (i : Fin p.N) : (-X i : MvPowerSeries (Fin p.N) K) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
  neg_mem (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem groupInverse_mul_one_add_C_mul_X {i : Fin p.N} (h : p.ε i = true) : groupInverse p i * (1 + C p.T * X i) = -X i := by
  rw [groupInverse_of_multiplicative p h, mul_assoc, MvPowerSeries.inv_mul_cancel _ (by rw [constantCoeff_one_add_C_mul_X]; exact one_ne_zero), mul_one]

theorem isAlgebraic_groupInverse (i : Fin p.N) : IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N)) (groupInverse p i) := by
  have : IsDomain (MvPowerSeries (Fin p.N) K) := NoZeroDivisors.to_isDomain _
  by_cases h : p.ε i = true
  · have hu0 : (1 + C p.T * X i : MvPowerSeries (Fin p.N) K) ≠ 0 := fun h0 => by
      have h3 := constantCoeff_one_add_C_mul_X p i
      rw [h0, map_zero] at h3
      exact zero_ne_one h3
    refine IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hu0)
      (isAlgebraic_algebraMap (⟨_, one_add_C_mul_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N))) ?_
    rw [mul_comm, groupInverse_mul_one_add_C_mul_X h]
    exact isAlgebraic_algebraMap (⟨_, neg_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N))
  · rw [groupInverse_of_not_multiplicative p (by simpa using h)]
    exact isAlgebraic_algebraMap (⟨_, neg_X_mem_polynomialSubalgebra i⟩ : polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N))

theorem groupInverse_mem_coeffSubalgebra (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) (i : Fin p.N) : groupInverse p i ∈ coeffSubalgebra (unitBall hP) (Fin p.N) := by
  by_cases h : p.ε i = true
  · rw [groupInverse_of_multiplicative p h]
    refine mul_mem (neg_mem (X_mem_coeffSubalgebra _ i)) (inv_mem_coeffSubalgebra ?_ (constantCoeff_one_add_C_mul_X p i))
    exact add_mem (one_mem _) (mul_mem (C_mem_coeffSubalgebra hF.T_le) (X_mem_coeffSubalgebra _ i))
  · rw [groupInverse_of_not_multiplicative p (by simpa using h)]
    exact neg_mem (X_mem_coeffSubalgebra _ i)

theorem isAdmissibleInvolution_inverseSubstAlgHom (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) : IsAdmissibleInvolution η (inverseSubstAlgHom p) where
  invol := inverseSubstAlgHom_inverseSubstAlgHom p
  bnd F t ht hFt d := by
    rw [inverseSubstAlgHom_apply]
    exact toFun_coeff_subst_le hP (constantCoeff_groupInverse p) (groupInverse_mem_coeffSubalgebra hP hF) ht hFt d
  alg := by
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · rw [inverseSubstAlgHom_C]
      exact isAlgebraic_algebraMap (⟨C f, Algebra.subset_adjoin (Or.inl ⟨f, trivial, rfl⟩)⟩ :
        polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N))
    · rw [inverseSubstAlgHom_X]
      exact isAlgebraic_groupInverse i

theorem isAdmissibleInvolution_inverseSubstAfterMap (hP : IsIsometricEmbedding η P) (hF : IsFamilyAt η R₀ S p) : IsAdmissibleInvolution η (inverseSubstAfterMap p) where
  invol := inverseSubstAfterMap_inverseSubstAfterMap p hF.grp
  bnd F t ht hFt d := by
    have hR : η.R = ⊤ := hP.1
    rw [inverseSubstAfterMap_apply]
    refine toFun_coeff_subst_le hP (constantCoeff_pairWithInverse p) (fun i => ?_) ht (fun D => ?_) d
    · cases i with
      | inl j => exact X_mem_coeffSubalgebra _ j
      | inr j => exact groupInverse_mem_coeffSubalgebra hP hF j
    · rw [Desingularization.SemistableReduction.BallFamilies.FlattenSeries.coeff_flattenMapAlgHom]
      have h3 := (hF.fixes_valuation (coeff (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv (Fin p.N) (Fin p.N) D).2 F) (by rw [hR]; trivial)).2
        (Desingularization.SemistableReduction.BallFamilies.FlattenSeries.sumExponentAddEquiv (Fin p.N) (Fin p.N) D).1
      rw [radiusPow_one, mul_one] at h3
      exact h3.trans (hFt _)
  alg := by
    rintro _ (⟨f, -, rfl⟩ | ⟨i, rfl⟩)
    · rw [inverseSubstAfterMap_C]
      exact isAlgebraic_expand hF f
    · rw [inverseSubstAfterMap_X]
      exact isAlgebraic_groupInverse i
end

end Desingularization.SemistableReduction.CubeTranslations.InverseSubstitution
