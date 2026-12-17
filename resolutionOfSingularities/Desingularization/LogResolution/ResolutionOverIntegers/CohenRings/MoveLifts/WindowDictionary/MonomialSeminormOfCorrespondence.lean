import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.BoundaryNormOfMonomials
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltNormChartDistance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TiltSeminormPointsCoverOfMoveRefinement

theorem monomialSeminormEqOfCorrespondence : MonomialSeminormEqOfCorrespondence.{u} := by
  intro p _ O _ _ _ Vp Λ kb _ _ _ _ _ red m t K _ _ jj F hcy TD D hD P' τP hc
  obtain ⟨jl, τ, hj, hτ, hC⟩ := hc
  obtain ⟨-, ⟨e, hxs, hxX⟩, -⟩ := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
  obtain ⟨hR, -, -, hspan, hη⟩ := hj
  obtain ⟨hRb, -, hηb⟩ := hτ
  have hi : ∀ i, e i ∈ D.C.xs := fun i => by
    rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let x := D.XR
  let xb := D.XRb
  have hm : ((∏ i, x (e i) ^ TD.α i : D.R) : TD.Kh) = ∏ i, TD.coord i ^ TD.α i := by
    push_cast; exact Finset.prod_congr rfl fun i _ => by rw [(hxX i).1]
  have hmb : ((∏ i, xb (e i) ^ TD.α i : D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ TD.α i := by
    push_cast; exact Finset.prod_congr rfl fun i _ => by rw [(hxX i).2.1]
  have hιm : D.ι (∏ i, x (e i) ^ TD.α i) = Ideal.Quotient.mk _ (∏ i, D.C.coord (e i) ^ TD.α i) := by
    simp only [map_prod, map_pow, x, D.hX _ (hi _)]
  have hιbm : D.ιb (∏ i, xb (e i) ^ TD.α i) = Ideal.Quotient.mk _ (∏ i, D.C.coord (e i) ^ TD.α i) := by
    simp only [map_prod, map_pow, xb, D.hXb _ (hi _)]
  have cy := hcy P'.ξ P'.dist
  have UN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P'.ξ P'.dist
  have hv1 : P'.seminorm (∏ i, TD.coord i ^ TD.α i) = (untiltNorm Vp P'.ξ (jl (∏ i, D.C.coord (e i) ^ TD.α i)) : ℝ) := by
    rw [← hm]; unfold UntiltPoint.seminorm; rw [dif_pos (hR _), hη _ _ hιm.symm, cy.2.2.2.2.2.1, cy.1]
  have hv2 : τP.seminorm (∏ i, TD.tiltCoord i ^ TD.α i) = (Vp.v (τ (∏ i, D.C.coord (e i) ^ TD.α i)) : ℝ) := by
    rw [← hmb]; unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPoint.seminorm
    rw [dif_pos (hRb _), hηb _ _ hιbm.symm, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.fractionNorm_algebraMap]
  rw [hv1, hv2]
  congr 1
  rw [map_prod, map_prod, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_prod Vp P'.dist, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_pow]
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_pow Vp P'.dist]
  congr 1
  have hb := hC.2.1 (e i) (hi i)
  rw [Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan] at hb
  have hxal : Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ) < 1 := hC.1.2
  rw [← UN.1 (τ (D.C.coord (e i)))]
  rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ Vp.v (τ (D.C.coord (e i)))) with h0 | hpos
  · rw [← h0, mul_zero, nonpos_iff_eq_zero] at hb
    exact UN.2.2.2.2.2.2.1 _ _ ((UN.2.2.2.2.1 _).1 hb)
  · refine Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ChartSchwarzLemma.untiltNorm_eq_of_untiltNorm_sub_lt Vp P'.dist (lt_of_le_of_lt hb ?_)
    rw [UN.1]
    calc Vp.v (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.boundaryMonomialAt D.C τ) * Vp.v (τ (D.C.coord (e i))) < 1 * Vp.v (τ (D.C.coord (e i))) :=
          mul_lt_mul_of_pos_right hxal hpos
      _ = _ := one_mul _

end TiltSeminormPointsCoverOfMoveRefinement

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
