import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots UntiltField UntiltRing untiltNorm untiltFieldNorm UntiltFieldIsValued UntiltNormIsValuation)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable {Vp : PerfectCompleteValuation p O} {Λ : Type u} [CommRing Λ] {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀]
  [Algebra Λ K₀] [Field KV] [Algebra Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {F₀ : InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}

theorem isUnitConstantCoeffOfNormOne : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.IsUnitConstantCoeffOfNormOne (Vp := Vp) (F₀ := F₀) (X' := X') (V := V) := by
  intro _ c P j τ hl a s hs hv
  have hu : P.seminorm (a : KV) = (untiltNorm Vp P.ξ (j s) : ℝ) := by
    obtain ⟨h, hη⟩ := hl.2.2 a s hs
    exact ReductionModUniformizer.v_eq_norm_of_algebraMap_eq P h _ hη
  have h1 : untiltNorm Vp P.ξ (j s) = 1 := by
    have : ((untiltNorm Vp P.ξ (j s) : ℝ≥0) : ℝ) = 1 := by rw [← hu]; exact hv
    exact_mod_cast this
  have hnl : ¬ Vp.v (WittVector.constantCoeff (j s)) < 1 := by
    rw [← Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.OpenUnitBallPoint.untiltNorm_lt_one_iff Vp P.dist, h1]; exact lt_irrefl 1
  have he : Vp.v (WittVector.constantCoeff (j s)) = 1 :=
    le_antisymm (Vp.le_one _) (not_lt.mp hnl)
  exact isUnit_of_dvd_one (Vp.dvd_of_le _ _ (by rw [he, map_one]))

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
