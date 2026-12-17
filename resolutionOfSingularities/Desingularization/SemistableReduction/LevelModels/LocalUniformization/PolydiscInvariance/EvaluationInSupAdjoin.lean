import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinPolynomialGenerators
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselRoots
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u

theorem evaluation_mem_sup_adjoin_of_mem_polynomialSubalgebra {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    {η : SeminormPoint vk K} {N : ℕ} (hcomp : ∀ c : k, ‖algebraMap k Ω c‖ = vk c) (hR : η.R = ⊤) (P : K →ₐ[k] Ω) (a : Fin N → Ω) (ι : boundedAlgebraicSeriesAlgebra η (Fin N) →ₐ[k] Ω)
    (hι : IsIsometricEvaluation η P a ι) (R : Subalgebra vk.integer K) (R' : Subalgebra (groundValuationRing k (normValuation Ω)) Ω) (hRR : (R' : Set Ω) = P '' (R : Set K))
    (Y : MvPowerSeries (Fin N) K) (hY : Y ∈ polynomialSubalgebra R (Fin N)) :
    ι ⟨Y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hY⟩ ∈ R' ⊔ Algebra.adjoin (groundValuationRing k (normValuation Ω)) (Set.range a) := by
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
    rw [algHom_algebraMap_eq ι r]
    exact Subalgebra.algebraMap_mem _ (⟨(r : k), (mem_groundValuationRing_iff_mem_integer hcomp _).2 r.2⟩ : groundValuationRing k (normValuation Ω))
  | add x y hx hy ihx ihy =>
    have hxy : (⟨x + y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R (add_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
        ⟨x, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hx⟩ + ⟨y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hy⟩ := rfl
    rw [hxy, map_add]
    exact add_mem ihx ihy
  | mul x y hx hy ihx ihy =>
    have hxy : (⟨x * y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R (mul_mem hx hy)⟩ : boundedAlgebraicSeriesAlgebra η (Fin N)) =
        ⟨x, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hx⟩ * ⟨y, polynomialSubalgebra_le_boundedAlgebraicSeriesAlgebra hR R hy⟩ := rfl
    rw [hxy, map_mul]
    exact mul_mem ihx ihy

theorem eval_map_apply {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (Q : Polynomial R) (x : R) :
    (Q.map f).eval (f x) = f (Q.eval x) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.CoeffSubalgebra
