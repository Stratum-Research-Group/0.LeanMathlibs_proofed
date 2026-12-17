import Desingularization.SemistableReduction.PolydiscInvariance.AdjoinGenerators
import Desingularization.SemistableReduction.StableCharts.HenselianRoots
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions
universe u

theorem apply_mem_sup_adjoin_of_mem_polynomialSubalgebra {k K : Type u} [Field k] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [Algebra k Ω]
    {η : Desingularization.LogRegularModels.SeminormPoint k K} {N : ℕ} (hR : η.R = ⊤) (P : K →ₐ[k] Ω) (a : Fin N → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω)
    (hι : IsIsometricEvaluation η P a ι) (R : Subalgebra k K) (R' : Subalgebra k Ω) (hRR : (R' : Set Ω) = P '' (R : Set K))
    (Y : MvPowerSeries (Fin N) K) (hY : Y ∈ polynomialSubalgebra R (Fin N)) :
    ι ⟨Y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hY⟩ ∈ R' ⊔ Algebra.adjoin k (Set.range a) := by
  induction hY using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨c, hc, rfl⟩ | ⟨j, rfl⟩
    · rw [hι.1 c]
      have hP : P c ∈ (R' : Set Ω) := by
        rw [hRR]
        exact ⟨c, hc, rfl⟩
      exact mem_sup_left hP
    · rw [hι.2.1 j]
      exact mem_sup_right (Algebra.subset_adjoin ⟨j, rfl⟩)
  | algebraMap r =>
    have e : (⟨algebraMap k _ r, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R (Subalgebra.algebraMap_mem _ r)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
        algebraMap k (boundedAlgebraicSeriesAlgebra η (Fin N)) r := rfl
    rw [e, ι.commutes]
    exact Subalgebra.algebraMap_mem _ r
  | add x y hx hy ihx ihy =>
    have e : (⟨x + y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R (add_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
        ⟨x, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hx⟩ + ⟨y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hy⟩ := rfl
    rw [e, map_add]
    exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have e : (⟨x * y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R (mul_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
        ⟨x, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hx⟩ * ⟨y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hy⟩ := rfl
    rw [e, map_mul]
    exact mul_mem ihx ihy

theorem eval_map_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : Polynomial R) (x : R) :
    (Q.map f).eval (f x) = f (Q.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

end Desingularization.SemistableReduction.CubeTranslations.CoefficientSubalgebra
