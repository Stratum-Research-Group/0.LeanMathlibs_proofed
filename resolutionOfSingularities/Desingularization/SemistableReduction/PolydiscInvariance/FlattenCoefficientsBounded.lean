import Desingularization.SemistableReduction.PolydiscInvariance.FlattenCoefficients
import Desingularization.SemistableReduction.PolydiscInvariance.PolynomialsAsBoundedSeries
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ₁ σ₂ : Type}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

noncomputable def mapCoeffsFlattenAlgHom (τ : K →ₐ[k] MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →ₐ[k] MvPowerSeries (σ₁ ⊕ σ₂) K :=
  { mapCoeffsFlattenRingHom τ.toRingHom with
    commutes' := fun c => by
      show mapCoeffsFlatten τ.toRingHom (algebraMap k (MvPowerSeries σ₂ K) c) = algebraMap k _ c
      rw [MvPowerSeries.algebraMap_apply, mapCoeffsFlatten_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k K (MvPowerSeries σ₁ K), AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply] }

theorem mapCoeffsFlattenAlgHom_apply (τ : K →ₐ[k] MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : mapCoeffsFlattenAlgHom τ F = mapCoeffsFlatten τ.toRingHom F := rfl

theorem coeff_mapCoeffsFlatten_sumExponentsEquiv_symm_zero (τ : K →ₐ[k] MvPowerSeries σ₁ K) (hid : ∀ f, constantCoeff (τ f) = f)
    (F : MvPowerSeries σ₂ K) (d : σ₂ →₀ ℕ) : coeff (sumExponentsEquiv.symm (0, d)) (mapCoeffsFlatten τ.toRingHom F) = coeff d F := by
  rw [coeff_mapCoeffsFlatten, Equiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply]; exact hid _

theorem mapCoeffsFlattenAlgHom_injective (τ : K →ₐ[k] MvPowerSeries σ₁ K) (hid : ∀ f, constantCoeff (τ f) = f) :
    Function.Injective (mapCoeffsFlattenAlgHom (σ₂ := σ₂) τ) := by
  intro F G h
  ext d
  rw [← coeff_mapCoeffsFlatten_sumExponentsEquiv_symm_zero τ hid F d, ← coeff_mapCoeffsFlatten_sumExponentsEquiv_symm_zero τ hid G d]
  exact congrArg (coeff _) h

theorem isAlgebraic_of_mem_boundedAlgebraicSeries {η : Desingularization.LogRegularModels.SeminormPoint k K} {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) :
    IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra k K) σ) F := by
  obtain ⟨-, G, hG0, hGc, hGe⟩ := hF
  have hGl : G ∈ Polynomial.lifts (algebraMap (polynomialSubalgebra (⊤ : Subalgebra k K) σ) (MvPowerSeries σ K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n; exact ⟨⟨_, hGc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hGl
  rw [Polynomial.coe_mapRingHom] at hq
  refine ⟨q, ?_, ?_⟩
  · rintro rfl; exact hG0 (by rw [← hq, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hGe]

theorem boundedAlgebraicSeriesAlgebra_le_algebraicClosure (η : Desingularization.LogRegularModels.SeminormPoint k K) : boundedAlgebraicSeriesAlgebra η σ ≤
    (Subalgebra.algebraicClosure (polynomialSubalgebra (⊤ : Subalgebra k K) σ) (MvPowerSeries σ K)).restrictScalars k :=
  Algebra.adjoin_le fun _ hF => isAlgebraic_of_mem_boundedAlgebraicSeries hF

section
variable {η : Desingularization.LogRegularModels.SeminormPoint k K} (hR : η.R = ⊤) (τ : K →ₐ[k] MvPowerSeries σ₁ K)
  (hfix : ∀ f d, η.v (coeff d (τ f)) ≤ η.v f) (hid : ∀ f, constantCoeff (τ f) = f)
  (hτE : ∀ f, τ f ∈ boundedAlgebraicSeriesAlgebra η σ₁)

include hR hτE in
theorem polynomialSubalgebra_map_mapCoeffsFlattenAlgHom_le : (polynomialSubalgebra (⊤ : Subalgebra k K) σ₂).map (mapCoeffsFlattenAlgHom τ) ≤ boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂) := by
  rw [polynomialSubalgebra, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, (⟨y, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
  · rw [mapCoeffsFlattenAlgHom_apply, mapCoeffsFlatten_C]; exact GaussNormIsometries.rename_mem_boundedAlgebraicSeriesAlgebra _ (hτE y)
  · rw [mapCoeffsFlattenAlgHom_apply, mapCoeffsFlatten_X]; exact BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _

include hR hfix hid hτE in
theorem mapCoeffsFlattenAlgHom_mem_boundedAlgebraicSeries {F : MvPowerSeries σ₂ K} (hF : F ∈ boundedAlgebraicSeries η σ₂) : mapCoeffsFlattenAlgHom τ F ∈ boundedAlgebraicSeries η (σ₁ ⊕ σ₂) := by
  obtain ⟨⟨t, -, hb⟩, G, hG0, hGc, hGe⟩ := hF
  refine GaussNormIsometries.mem_boundedAlgebraicSeries_of_isBoundedOnPolydisc (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_
  · rw [GaussNormIsometries.radiusPow_one, mul_one, mapCoeffsFlattenAlgHom_apply, coeff_mapCoeffsFlatten]
    have := hb (sumExponentsEquiv d).2; rw [GaussNormIsometries.radiusPow_one, mul_one] at this
    exact (hfix _ _).trans this
  set B := polynomialSubalgebra (⊤ : Subalgebra k K) (σ₁ ⊕ σ₂)
  set A := Subalgebra.algebraicClosure B (MvPowerSeries (σ₁ ⊕ σ₂) K)
  have hGl : G.map (mapCoeffsFlattenAlgHom τ).toRingHom ∈ Polynomial.lifts (algebraMap A (MvPowerSeries (σ₁ ⊕ σ₂) K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]; intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, boundedAlgebraicSeriesAlgebra_le_algebraicClosure η (polynomialSubalgebra_map_mapCoeffsFlattenAlgHom_le hR τ hτE ⟨_, hGc n, rfl⟩)⟩, rfl⟩
  obtain ⟨q, hq⟩ := hGl
  rw [Polynomial.coe_mapRingHom] at hq
  have hA : IsAlgebraic A (mapCoeffsFlattenAlgHom τ F) := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      apply hG0
      rw [Polynomial.map_zero] at hq
      exact (Polynomial.map_eq_zero_iff (f := (mapCoeffsFlattenAlgHom τ).toRingHom) (mapCoeffsFlattenAlgHom_injective τ hid)).1 hq.symm
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map]
      have := Polynomial.eval₂_at_apply (p := G) (mapCoeffsFlattenAlgHom (σ₂ := σ₂) τ).toRingHom F
      exact this.trans (by rw [hGe, map_zero])
  exact hA.restrictScalars B

include hR hfix hid hτE in
theorem mapCoeffsFlattenAlgHom_mem_boundedAlgebraicSeriesAlgebra {F : MvPowerSeries σ₂ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ₂) : mapCoeffsFlattenAlgHom τ F ∈ boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂) := by
  have : boundedAlgebraicSeriesAlgebra η σ₂ ≤ (boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂)).comap (mapCoeffsFlattenAlgHom τ) :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (mapCoeffsFlattenAlgHom_mem_boundedAlgebraicSeries hR τ hfix hid hτE hG)
  exact this hF

include hfix hid in
theorem gaussNorm_mapCoeffsFlattenAlgHom {F : MvPowerSeries σ₂ K} (hb : GaussNormIsometries.BoundedCoeffs η F) : gaussNorm η (mapCoeffsFlattenAlgHom τ F) = gaussNorm η F := by
  obtain ⟨t, ht0, ht⟩ := hb
  have hbT : GaussNormIsometries.BoundedCoeffs η (mapCoeffsFlattenAlgHom τ F) :=
    ⟨t, ht0, fun d => by rw [mapCoeffsFlattenAlgHom_apply, coeff_mapCoeffsFlatten]; exact (hfix _ _).trans (ht _)⟩
  refine le_antisymm (GaussNormIsometries.gaussNorm_le fun d => ?_) (GaussNormIsometries.gaussNorm_le fun d => ?_)
  · rw [mapCoeffsFlattenAlgHom_apply, coeff_mapCoeffsFlatten]; exact (hfix _ _).trans (GaussNormIsometries.le_gaussNorm ⟨t, ht0, ht⟩ _)
  · rw [← coeff_mapCoeffsFlatten_sumExponentsEquiv_symm_zero τ hid F d, ← mapCoeffsFlattenAlgHom_apply]; exact GaussNormIsometries.le_gaussNorm hbT _

noncomputable def mapCoeffsFlattenBounded : boundedAlgebraicSeriesAlgebra η σ₂ →ₐ[k] boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂) :=
  ((mapCoeffsFlattenAlgHom τ).comp (boundedAlgebraicSeriesAlgebra η σ₂).val).codRestrict _ fun x => mapCoeffsFlattenAlgHom_mem_boundedAlgebraicSeriesAlgebra hR τ hfix hid hτE x.2

theorem coe_mapCoeffsFlattenBounded (F : boundedAlgebraicSeriesAlgebra η σ₂) : (mapCoeffsFlattenBounded hR τ hfix hid hτE F : MvPowerSeries (σ₁ ⊕ σ₂) K) = mapCoeffsFlattenAlgHom τ F.1 := rfl
end

end Desingularization.SemistableReduction.CubeTranslations.GroupLawSubstitution
