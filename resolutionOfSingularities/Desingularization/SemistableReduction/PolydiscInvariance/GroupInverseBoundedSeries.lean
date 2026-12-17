import Desingularization.SemistableReduction.PolydiscInvariance.GroupInverseCommonDenominator
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.Henselization
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries Desingularization.SemistableReduction.BallFamilies.FlattenSeries
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {p : LocalPresentation k K} {η : Desingularization.LogRegularModels.SeminormPoint k K}

theorem groupInverseSubstAlgHom_mem_boundedAlgebraicSeries (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeries η (Fin p.N)) : groupInverseSubstAlgHom p F ∈ boundedAlgebraicSeries η (Fin p.N) := by
  classical
  obtain ⟨⟨t, hBd⟩, G, hG0, hGc, hAuxSeriesVanishes⟩ := hF
  have hb : ∀ d, η.v (coeff d F) ≤ t := fun d => by
    have := hBd.2 d
    rwa [radiusPow_one, mul_one] at this
  have ht : 0 ≤ t := (η.nonneg _).trans (hb 0)
  refine ⟨⟨t, fun d => by rw [hR]; trivial, fun d => ?_⟩, ?_⟩
  · rw [radiusPow_one, mul_one, groupInverseSubstAlgHom_apply]
    exact toFun_coeff_subst_groupInverseSubst_le hR hT ht hb d
  have hex : ∀ j, ∃ n : ℕ, commonDenominator p ^ n * groupInverseSubstAlgHom p (G.coeff j) ∈ polynomialSubalgebra (⊤ : Subalgebra k K) (Fin p.N) :=
    fun j => exists_commonDenominator_pow_mul_mem (polynomialSubalgebra_mono le_top _ (hGc j))
  choose n hn using hex
  set M := ∑ j ∈ Finset.range (G.natDegree + 1), n j
  set φr : MvPowerSeries (Fin p.N) K →+* MvPowerSeries (Fin p.N) K := (groupInverseSubstAlgHom p).toRingHom
  refine ⟨Polynomial.C (commonDenominator p ^ M) * G.map φr, ?_, fun j => ?_, ?_⟩
  · refine mul_ne_zero (Polynomial.C_ne_zero.2 (pow_ne_zero _ commonDenominator_ne_zero)) ?_
    intro h
    apply hG0
    exact Polynomial.map_injective φr groupInverseSubstAlgHom_injective (by rw [h, Polynomial.map_zero])
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_map]
    by_cases hj : G.coeff j = 0
    · rw [hj, map_zero, mul_zero]
      exact zero_mem _
    have hle : n j ≤ M :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hj)))
    have e : commonDenominator p ^ M * φr (G.coeff j) = commonDenominator p ^ (M - n j) * (commonDenominator p ^ n j * groupInverseSubstAlgHom p (G.coeff j)) := by
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rfl
    rw [e]
    exact mul_mem (pow_mem commonDenominator_mem_polynomialSubalgebra _) (hn j)
  · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]
    have : Polynomial.eval₂ φr (groupInverseSubstAlgHom p F) G = φr (G.eval F) := Polynomial.eval₂_hom φr F
    rw [this, hAuxSeriesVanishes, map_zero, mul_zero]

theorem groupInverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : groupInverseSubstAlgHom p F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N) := by
  have h1 : groupInverseSubstAlgHom p F ∈ (boundedAlgebraicSeriesAlgebra η (Fin p.N)).map (groupInverseSubstAlgHom p) := ⟨F, hF, rfl⟩
  rw [boundedAlgebraicSeriesAlgebra, AlgHom.map_adjoin] at h1
  refine Algebra.adjoin_mono ?_ h1
  rintro _ ⟨G, hG, rfl⟩
  exact groupInverseSubstAlgHom_mem_boundedAlgebraicSeries hR hT hG

theorem gaussNorm_groupInverseSubstAlgHom_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : gaussNorm η (groupInverseSubstAlgHom p F) ≤ gaussNorm η F := by
  refine gaussNorm_le fun d => ?_
  rw [groupInverseSubstAlgHom_apply]
  exact toFun_coeff_subst_groupInverseSubst_le hP.1 hT (Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries.gaussNorm_nonneg F) (Desingularization.SemistableReduction.CubeTranslations.GaussNormIsometries.le_gaussNorm (boundedCoeffs_of_mem hP hF)) d

theorem gaussNorm_groupInverseSubstAlgHom {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {P : K →ₐ[k] Ω} (hP : IsIsometricEmbedding η P) (hT : η.v p.T ≤ 1) {F : MvPowerSeries (Fin p.N) K}
    (hF : F ∈ boundedAlgebraicSeriesAlgebra η (Fin p.N)) : gaussNorm η (groupInverseSubstAlgHom p F) = gaussNorm η F := by
  refine le_antisymm (gaussNorm_groupInverseSubstAlgHom_le hP hT hF) ?_
  have := gaussNorm_groupInverseSubstAlgHom_le hP hT (groupInverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra hP.1 hT hF)
  rwa [groupInverseSubstAlgHom_groupInverseSubstAlgHom] at this

noncomputable def groupInverseOnBoundedSeries (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) : boundedAlgebraicSeriesAlgebra η (Fin p.N) →ₐ[k] boundedAlgebraicSeriesAlgebra η (Fin p.N) :=
  ((groupInverseSubstAlgHom p).comp (boundedAlgebraicSeriesAlgebra η (Fin p.N)).val).codRestrict (boundedAlgebraicSeriesAlgebra η (Fin p.N)) (fun x => groupInverseSubstAlgHom_mem_boundedAlgebraicSeriesAlgebra hR hT x.2)

theorem coe_groupInverseOnBoundedSeries (hR : η.R = ⊤) (hT : η.v p.T ≤ 1) (x : boundedAlgebraicSeriesAlgebra η (Fin p.N)) :
    (groupInverseOnBoundedSeries hR hT x : MvPowerSeries (Fin p.N) K) = groupInverseSubstAlgHom p x.1 := rfl

end Desingularization.SemistableReduction.CubeTranslations.Henselization
