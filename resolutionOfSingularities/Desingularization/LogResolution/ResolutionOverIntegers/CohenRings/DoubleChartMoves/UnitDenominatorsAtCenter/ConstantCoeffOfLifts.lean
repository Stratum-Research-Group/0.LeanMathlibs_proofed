import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.UniformizerCorrespondenceConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.CorrespondenceModUniformizer
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.MovedPointLifts.ConstantCoeffMemSpanMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltLocalRing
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

theorem constantCoeffMulMemSpanOfLifts : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift.ConstantCoeffMulMemSpanOfLifts (Vp := Vp) (F₀ := F₀) (N := N) (X' := X') (V := V) := by
  intro _ _ c c' P j τ j' τ' _ hL hL' a a₂ a₃ s s₂ s₃ hs hs₂ hs₃ hx
  obtain ⟨h1, e1⟩ := hL.2.2 a s hs
  obtain ⟨h2, e2⟩ := hL'.2.2 a₂ s₂ hs₂
  obtain ⟨h3, e3⟩ := hL'.2.2 a₃ s₃ hs₃
  obtain ⟨h0, e0⟩ := hL'.2.2 0 (c'.C.definingEquation p)
    (by rw [map_zero, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
  simp only [AlgHom.id_apply] at h1 h2 h3 h0 e1 e2 e3 e0
  have hprod : (⟨_, h1⟩ : P.R) * ⟨_, h2⟩ = ⟨_, h3⟩ := Subtype.ext hx
  have hm : j s * j' s₂ - j' s₃ ∈ Ideal.span {P.ξ} := by
    apply ReductionModUniformizer.mem_span_of_algebraMap_eq_zero P
    rw [map_sub, map_mul, map_sub, map_mul, e1, e2, e3, ← map_mul, hprod, sub_self]
  have h00 : (⟨_, h0⟩ : P.R) = 0 := Subtype.ext (by simp)
  have hF : j' (c'.C.definingEquation p) ∈ Ideal.span {P.ξ} := by
    apply ReductionModUniformizer.mem_span_of_algebraMap_eq_zero P
    rw [e0, h00, map_zero]
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 hF
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 hm
  have hU : IsUnit u := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.isUnitOfDistinguishedDvd Vp P.ξ _ u P.dist (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.liftEquationIsDistinguished Vp c'.n c'.S c'.C j' τ' hL'.2.1)
    (by rw [← hu, mul_comm])
  obtain ⟨uu, rfl⟩ := hU
  have hcc := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BaseChartTransition.constantCoeffMemSpanMonomial p O Vp c'.n c'.S c'.C j' τ' hL'.2.1
  have key : j s * j' s₂ - j' s₃ = j' (c'.C.definingEquation p) * (w * ↑uu⁻¹) := by
    rw [← hw, ← hu]
    calc w * P.ξ = w * P.ξ * ((↑uu : WittVector p O) * ↑uu⁻¹) := by rw [Units.mul_inv, mul_one]
      _ = ↑uu * P.ξ * (w * ↑uu⁻¹) := by ring
  have hc2 : WittVector.constantCoeff (j s * j' s₂ - j' s₃) ∈ Ideal.span {∏ i, τ' i ^ c'.C.α i} := by
    rw [key, map_mul]; exact Ideal.mul_mem_right _ _ hcc
  simpa only [map_sub, map_mul] using hc2

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.CenterOfChartLift
