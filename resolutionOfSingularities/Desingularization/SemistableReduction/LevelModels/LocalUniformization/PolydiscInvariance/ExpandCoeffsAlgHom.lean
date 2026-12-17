import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.ExpandCoeffs
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.PolynomialsInBoundedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ σ₁ σ₂ : Type}

instance instIsDomainMvPowerSeries : IsDomain (MvPowerSeries σ K) := NoZeroDivisors.to_isDomain _

noncomputable def expandCoeffsAlgHom (τ : K →ₐ[k] MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →ₐ[k] MvPowerSeries (σ₁ ⊕ σ₂) K :=
  { expandCoeffsRingHom τ.toRingHom with
    commutes' := fun c => by
      show expandCoeffsFun τ.toRingHom (algebraMap k (MvPowerSeries σ₂ K) c) = algebraMap k _ c
      rw [MvPowerSeries.algebraMap_apply, expandCoeffsFun_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes,
        IsScalarTower.algebraMap_apply k K (MvPowerSeries σ₁ K), AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply] }

theorem expandCoeffsAlgHom_apply (τ : K →ₐ[k] MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : expandCoeffsAlgHom τ F = expandCoeffsFun τ.toRingHom F := rfl

theorem coeff_inr_expandCoeffsFun (τ : K →ₐ[k] MvPowerSeries σ₁ K) (hid : ∀ f, constantCoeff (τ f) = f)
    (F : MvPowerSeries σ₂ K) (d : σ₂ →₀ ℕ) : coeff (sumExponentEquiv.symm (0, d)) (expandCoeffsFun τ.toRingHom F) = coeff d F := by
  rw [coeff_expandCoeffsFun, Equiv.apply_symm_apply, coeff_zero_eq_constantCoeff_apply]
  exact hid _

theorem expandCoeffsAlgHom_injective (τ : K →ₐ[k] MvPowerSeries σ₁ K) (hid : ∀ f, constantCoeff (τ f) = f) :
    Function.Injective (expandCoeffsAlgHom (σ₂ := σ₂) τ) := by
  intro F G h
  ext d
  rw [← coeff_inr_expandCoeffsFun τ hid F d, ← coeff_inr_expandCoeffsFun τ hid G d]
  exact congrArg (coeff _) h

theorem isAlgebraic_of_mem_boundedAlgebraicSeries {η : SeminormPoint vk K} {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) :
    IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) F := by
  obtain ⟨-, G, hG0, hGc, hGe⟩ := hF
  have hGl : G ∈ Polynomial.lifts (algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hGc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hGl
  rw [Polynomial.coe_mapRingHom] at hq
  refine ⟨q, ?_, ?_⟩
  · rintro rfl
    exact hG0 (by rw [← hq, Polynomial.map_zero])
  · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hGe]

theorem boundedAlgebraicSeriesAlgebra_le_algebraicClosure (η : SeminormPoint vk K) : (boundedAlgebraicSeriesAlgebra η σ).restrictScalars vk.integer ≤
    (Subalgebra.algebraicClosure (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)).restrictScalars
      vk.integer := by
  intro F hF
  have hF' : F ∈ Algebra.adjoin k (boundedAlgebraicSeries η σ) := hF
  show F ∈ Subalgebra.algebraicClosure (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)
  refine Algebra.adjoin_induction
    (p := fun x _ => x ∈ Subalgebra.algebraicClosure (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K))
    (fun _ h => isAlgebraic_of_mem_boundedAlgebraicSeries h) (fun c => ?_) (fun _ _ _ _ hx hy => add_mem hx hy)
    (fun _ _ _ _ hx hy => mul_mem hx hy) hF'
  have hc : algebraMap k (MvPowerSeries σ K) c = algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)
      ⟨C (algebraMap k K c), BoundedAlgebraicSeries.C_mem_polynomialSubalgebra _⟩ := by
    rw [MvPowerSeries.algebraMap_apply]
    rfl
  rw [hc]
  exact Subalgebra.algebraMap_mem _ _

section
variable {η : SeminormPoint vk K} (hR : η.R = ⊤) (τ : K →ₐ[k] MvPowerSeries σ₁ K)
  (hfix : ∀ f d, η.v (coeff d (τ f)) ≤ η.v f) (hid : ∀ f, constantCoeff (τ f) = f)
  (hτE : ∀ f, τ f ∈ boundedAlgebraicSeriesAlgebra η σ₁)

include hR hτE in
theorem map_polynomialSubalgebra_expandCoeffsAlgHom_le : (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ₂).map (AlgHom.restrictScalars vk.integer (expandCoeffsAlgHom τ)) ≤
    (boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂)).restrictScalars vk.integer := by
  rw [polynomialSubalgebra, AlgHom.map_adjoin]
  refine Algebra.adjoin_le ?_
  rintro _ ⟨_, (⟨y, -, rfl⟩ | ⟨i, rfl⟩), rfl⟩
  · show expandCoeffsAlgHom τ (C y) ∈ boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂)
    rw [expandCoeffsAlgHom_apply, expandCoeffsFun_C]
    exact IsometricAutomorphisms.rename_mem_boundedAlgebraicSeriesAlgebra _ (hτE y)
  · show expandCoeffsAlgHom τ (X i) ∈ boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂)
    rw [expandCoeffsAlgHom_apply, expandCoeffsFun_X]
    exact BoundedAlgebraicSeries.X_mem_boundedAlgebraicSeriesAlgebra hR _

include hR hfix hid hτE in
theorem expandCoeffsAlgHom_mem_boundedAlgebraicSeries {F : MvPowerSeries σ₂ K} (hF : F ∈ boundedAlgebraicSeries η σ₂) : expandCoeffsAlgHom τ F ∈ boundedAlgebraicSeries η (σ₁ ⊕ σ₂) := by
  obtain ⟨⟨t, -, hb⟩, G, hG0, hGc, hGe⟩ := hF
  refine IsometricAutomorphisms.mem_boundedAlgebraicSeries_of_isAlgebraic (t := t) ⟨fun d => by rw [hR]; trivial, fun d => ?_⟩ ?_
  · rw [IsometricAutomorphisms.radiusPow_one, mul_one, expandCoeffsAlgHom_apply, coeff_expandCoeffsFun]
    have := hb (sumExponentEquiv d).2
    rw [IsometricAutomorphisms.radiusPow_one, mul_one] at this
    exact (hfix _ _).trans this
  set B := polynomialSubalgebra (⊤ : Subalgebra vk.integer K) (σ₁ ⊕ σ₂)
  set A := Subalgebra.algebraicClosure B (MvPowerSeries (σ₁ ⊕ σ₂) K)
  have hGl : G.map (expandCoeffsAlgHom τ).toRingHom ∈ Polynomial.lifts (algebraMap A (MvPowerSeries (σ₁ ⊕ σ₂) K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, boundedAlgebraicSeriesAlgebra_le_algebraicClosure η (map_polynomialSubalgebra_expandCoeffsAlgHom_le hR τ hτE ⟨_, hGc n, rfl⟩)⟩, rfl⟩
  obtain ⟨q, hq⟩ := hGl
  rw [Polynomial.coe_mapRingHom] at hq
  have hA : IsAlgebraic A (expandCoeffsAlgHom τ F) := by
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      apply hG0
      rw [Polynomial.map_zero] at hq
      exact (Polynomial.map_eq_zero_iff (f := (expandCoeffsAlgHom τ).toRingHom) (expandCoeffsAlgHom_injective τ hid)).1 hq.symm
    · rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, Polynomial.eval_map]
      have := Polynomial.eval₂_at_apply (p := G) (expandCoeffsAlgHom (σ₂ := σ₂) τ).toRingHom F
      exact this.trans (by rw [hGe, map_zero])
  exact hA.restrictScalars B

include hR hfix hid hτE in
theorem expandCoeffsAlgHom_mem_boundedAlgebraicSeriesAlgebra {F : MvPowerSeries σ₂ K} (hF : F ∈ boundedAlgebraicSeriesAlgebra η σ₂) : expandCoeffsAlgHom τ F ∈ boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂) := by
  have : boundedAlgebraicSeriesAlgebra η σ₂ ≤ (boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂)).comap (expandCoeffsAlgHom τ) :=
    Algebra.adjoin_le fun G hG => Algebra.subset_adjoin (expandCoeffsAlgHom_mem_boundedAlgebraicSeries hR τ hfix hid hτE hG)
  exact this hF

include hfix hid in
theorem gaussNorm_expandCoeffsAlgHom {F : MvPowerSeries σ₂ K} (hb : IsometricAutomorphisms.IsBoundedCoeff η F) : gaussNorm η (expandCoeffsAlgHom τ F) = gaussNorm η F := by
  obtain ⟨t, ht0, ht⟩ := hb
  have hbT : IsometricAutomorphisms.IsBoundedCoeff η (expandCoeffsAlgHom τ F) :=
    ⟨t, ht0, fun d => by rw [expandCoeffsAlgHom_apply, coeff_expandCoeffsFun]; exact (hfix _ _).trans (ht _)⟩
  refine le_antisymm (IsometricAutomorphisms.gaussNorm_le fun d => ?_) (IsometricAutomorphisms.gaussNorm_le fun d => ?_)
  · rw [expandCoeffsAlgHom_apply, coeff_expandCoeffsFun]
    exact (hfix _ _).trans (IsometricAutomorphisms.le_gaussNorm ⟨t, ht0, ht⟩ _)
  · rw [← coeff_inr_expandCoeffsFun τ hid F d, ← expandCoeffsAlgHom_apply]
    exact IsometricAutomorphisms.le_gaussNorm hbT _

noncomputable def expandCoeffsOnBoundedAlgebraic : boundedAlgebraicSeriesAlgebra η σ₂ →ₐ[k] boundedAlgebraicSeriesAlgebra η (σ₁ ⊕ σ₂) :=
  ((expandCoeffsAlgHom τ).comp (boundedAlgebraicSeriesAlgebra η σ₂).val).codRestrict _ fun x => expandCoeffsAlgHom_mem_boundedAlgebraicSeriesAlgebra hR τ hfix hid hτE x.2

theorem coe_expandCoeffsOnBoundedAlgebraic (F : boundedAlgebraicSeriesAlgebra η σ₂) : (expandCoeffsOnBoundedAlgebraic hR τ hfix hid hτE F : MvPowerSeries (σ₁ ⊕ σ₂) K) = expandCoeffsAlgHom τ F.1 := rfl
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.GroupLawSubstitution
