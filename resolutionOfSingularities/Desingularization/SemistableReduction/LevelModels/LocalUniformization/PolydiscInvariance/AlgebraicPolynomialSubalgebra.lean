import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.RenameBoundedSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MapBoundedAlgebraicSeries
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AlgebraicityOfBoundedSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem isAlgebraic_polynomialSubalgebra_of_eval_eq_zero {σ : Type} {F : MvPowerSeries σ K} (G : Polynomial (MvPowerSeries σ K)) (hG0 : G ≠ 0)
    (hGc : ∀ i, G.coeff i ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (hGe : G.eval F = 0) :
    IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) F := by
  have hl : G ∈ Polynomial.lifts
      (algebraMap (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) (MvPowerSeries σ K)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    exact ⟨⟨_, hGc n⟩, rfl⟩
  obtain ⟨q, hq⟩ := hl
  rw [Polynomial.coe_mapRingHom] at hq
  refine ⟨q, fun h0 => hG0 (by rw [← hq, h0, Polynomial.map_zero]), ?_⟩
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, hq, hGe]

theorem isAlgebraic_of_mem_boundedAlgebraicSeries {σ : Type} {η : SeminormPoint vk K} {F : MvPowerSeries σ K} (hF : F ∈ boundedAlgebraicSeries η σ) :
    IsAlgebraic (polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ) F := by
  obtain ⟨-, G, hG0, hGc, hGe⟩ := hF
  exact isAlgebraic_polynomialSubalgebra_of_eval_eq_zero G hG0 hGc hGe

theorem C_mem_polynomialSubalgebra {σ : Type} (f : K) :
    (C f : MvPowerSeries σ K) ∈ polynomialSubalgebra (⊤ : Subalgebra vk.integer K) σ :=
  Algebra.subset_adjoin (Set.mem_union_left _ ⟨f, Algebra.mem_top, rfl⟩)

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.AlgebraicityOfBoundedSeries
