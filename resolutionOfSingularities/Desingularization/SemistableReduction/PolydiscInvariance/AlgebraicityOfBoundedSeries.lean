import Desingularization.SemistableReduction.PolydiscInvariance.BoundedSeriesFractionField
open scoped BigOperators NNReal
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.BoundedAlgebraicSeries
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {η : Desingularization.LogRegularModels.SeminormPoint k K}

section
variable (hR : η.R = ⊤) [Algebra (PolynomialFractionField K σ) (BoundedFractionField η σ)]
  (hψ : ∀ p : MvPolynomial σ K, algebraMap (PolynomialFractionField K σ) (BoundedFractionField η σ) (algebraMap _ (PolynomialFractionField K σ) p) = polynomialToFractionField hR p)
include hψ

theorem isAlgebraic_algebraMap_of_mem_boundedAlgebraicSeries {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) (hE : F ∈ boundedAlgebraicSeriesAlgebra η σ) :
    IsAlgebraic (PolynomialFractionField K σ) (algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ) ⟨F, hE⟩) := by
  obtain ⟨-, G, hG0, hGc, hGe⟩ := hF
  have hl : G ∈ Polynomial.lifts (coeAlgHom k : MvPolynomial σ K →ₐ[k] MvPowerSeries σ K).toRingHom := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    obtain ⟨p, hp⟩ := polynomialSubalgebra_le_range_coeAlgHom (k := k) (hGc n)
    exact ⟨p, hp⟩
  obtain ⟨G₀, hG₀⟩ := hl
  have h0 : G₀ ≠ 0 := by
    rintro rfl
    exact hG0 (by rw [← hG₀, map_zero])
  refine ⟨G₀.map (algebraMap _ (PolynomialFractionField K σ)), (Polynomial.map_ne_zero_iff
    (IsFractionRing.injective (MvPolynomial σ K) (PolynomialFractionField K σ))).2 h0, ?_⟩
  have hcomp : (algebraMap (PolynomialFractionField K σ) (BoundedFractionField η σ)).comp (algebraMap (MvPolynomial σ K) (PolynomialFractionField K σ)) =
      (algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ)).comp (polynomialToBounded (k := k) hR).toRingHom := by
    ext p
    · simp only [RingHom.comp_apply]
      rw [hψ]
      rfl
    · simp only [RingHom.comp_apply]
      rw [hψ]
      rfl
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂]
  convert map_zero (algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ))
  apply Subtype.ext
  refine (Polynomial.hom_eval₂ G₀ (polynomialToBounded (k := k) hR).toRingHom (boundedAlgebraicSeriesAlgebra η σ).val.toRingHom ⟨F, hE⟩).trans ?_
  rw [ZeroMemClass.coe_zero, ← hGe, ← hG₀, Polynomial.coe_mapRingHom, Polynomial.eval_map]
  rfl

end

section
variable (hR : η.R = ⊤) [Algebra (PolynomialFractionField K σ) (BoundedFractionField η σ)] [IsScalarTower k (PolynomialFractionField K σ) (BoundedFractionField η σ)]
  (hψ : ∀ p : MvPolynomial σ K, algebraMap (PolynomialFractionField K σ) (BoundedFractionField η σ) (algebraMap _ (PolynomialFractionField K σ) p) = polynomialToFractionField hR p)
include hψ

theorem isAlgebraic_algebraMap (x : boundedAlgebraicSeriesAlgebra η σ) : IsAlgebraic (PolynomialFractionField K σ) (algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ) x) := by
  obtain ⟨x, hx⟩ := x
  let S := Subalgebra.algebraicClosure (PolynomialFractionField K σ) (BoundedFractionField η σ)
  change algebraMap (boundedAlgebraicSeriesAlgebra η σ) (BoundedFractionField η σ) ⟨x, hx⟩ ∈ S
  induction hx using Algebra.adjoin_induction with
  | mem F hF => exact isAlgebraic_algebraMap_of_mem_boundedAlgebraicSeries hR hψ hF _
  | algebraMap r =>
    have : (⟨algebraMap k _ r, Subalgebra.algebraMap_mem _ r⟩ : boundedAlgebraicSeriesAlgebra η σ) =
        algebraMap k (boundedAlgebraicSeriesAlgebra η σ) r := rfl
    rw [this, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply k (PolynomialFractionField K σ) (BoundedFractionField η σ)]
    exact S.algebraMap_mem _
  | add x y hx hy ihx ihy =>
    have : (⟨x + y, (boundedAlgebraicSeriesAlgebra η σ).add_mem hx hy⟩ : boundedAlgebraicSeriesAlgebra η σ) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, RingHom.map_add]
    exact S.add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have : (⟨x * y, (boundedAlgebraicSeriesAlgebra η σ).mul_mem hx hy⟩ : boundedAlgebraicSeriesAlgebra η σ) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul]
    exact S.mul_mem ihx ihy

theorem isAlgebraic_boundedFractionField : Algebra.IsAlgebraic (PolynomialFractionField K σ) (BoundedFractionField η σ) := by
  refine ⟨fun z => ?_⟩
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := boundedAlgebraicSeriesAlgebra η σ) z
  rw [div_eq_mul_inv]
  exact (Subalgebra.algebraicClosure (PolynomialFractionField K σ) (BoundedFractionField η σ)).mul_mem (isAlgebraic_algebraMap hR hψ x)
    (IsAlgebraic.inv (isAlgebraic_algebraMap hR hψ y))

end
