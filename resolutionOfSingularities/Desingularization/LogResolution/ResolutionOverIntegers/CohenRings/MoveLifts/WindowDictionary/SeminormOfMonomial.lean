import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.MonomialIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.SchwarzUntiltNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GaussNormProperties
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

universe u

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

namespace BoundaryMonomialIdeal

theorem seminorm_monomial_eq_of_corresponds {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
    {Λ kb : Type u} [CommRing Λ] [Field kb] {m : ℕ} {t : Fin m → Λ} {red : Λ →+* kb}
    {K : Type u} [Field K] [Algebra Λ K] {jj : ℕ} {F : EquivariantBoundaryVariety Λ K jj} (TD : TiltProductData Vp Λ kb red K t jj F)
    (D : DoubleChart p Λ TD.Kh kb TD.Kb) (hD : D ∈ TD.T.ch) (P' : UntiltPoint Vp Λ TD.Kh t) (τP : TiltPoint Vp kb TD.Kb)
    (b : Fin TD.r → ℕ) (hc : D.Corresponds Vp P' τP) :
    P'.seminorm (∏ i, TD.coord i ^ b i) = τP.seminorm (∏ i, TD.tiltCoord i ^ b i) := by
  obtain ⟨jl, τ, hj, hτ, hC⟩ := hc
  letI := D.instCommRingChartRing
  obtain ⟨-, ⟨e, hxs, hxX⟩, -⟩ := TD.clauses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 D hD
  have hi : ∀ i, e i ∈ D.C.xs := fun i => by rw [hxs]; exact Finset.mem_map_of_mem _ (Finset.mem_univ i)
  let x := D.XR
  let xb := D.XRb
  obtain ⟨hR, -, -, hspan, hη⟩ := hj
  obtain ⟨hRb, -, hηb⟩ := hτ
  have hm : ((∏ i, x (e i) ^ b i : D.R) : TD.Kh) = ∏ i, TD.coord i ^ b i := by
    push_cast; exact Finset.prod_congr rfl fun i _ => by exact congrArg (· ^ b i) (hxX i).1
  have hmb : ((∏ i, xb (e i) ^ b i : D.Rb) : TD.Kb) = ∏ i, TD.tiltCoord i ^ b i := by
    push_cast; exact Finset.prod_congr rfl fun i _ => by exact congrArg (· ^ b i) (hxX i).2.1
  have hιm : D.ι (∏ i, x (e i) ^ b i) = Ideal.Quotient.mk _ (∏ i, D.C.coord (e i) ^ b i) := by
    simp only [map_prod, map_pow, x, D.hX _ (hi _)]
  have hιbm : D.ιb (∏ i, xb (e i) ^ b i) = Ideal.Quotient.mk _ (∏ i, D.C.coord (e i) ^ b i) := by
    simp only [map_prod, map_pow, xb, D.hXb _ (hi _)]
  have cy := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp P'.ξ P'.dist
  have UN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P'.ξ P'.dist
  have hv1 : P'.seminorm (∏ i, TD.coord i ^ b i) = (untiltNorm Vp P'.ξ (jl (∏ i, D.C.coord (e i) ^ b i)) : ℝ) := by
    rw [← hm]; unfold UntiltPoint.seminorm; rw [dif_pos (hR _), hη _ _ hιm.symm, cy.2.2.2.2.2.1, cy.1]
  have hv2 : τP.seminorm (∏ i, TD.tiltCoord i ^ b i) = (Vp.v (τ (∏ i, D.C.coord (e i) ^ b i)) : ℝ) := by
    rw [← hmb]; unfold TiltPoint.seminorm; rw [dif_pos (hRb _), hηb _ _ hιbm.symm]
    exact congrArg _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.fractionFieldNorm_algebraMap Vp _)
  rw [hv1, hv2]
  congr 1
  rw [map_prod, map_prod, SchwarzLemma.untiltNorm_prod Vp P'.dist, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [map_pow]
  rw [SchwarzLemma.untiltNorm_pow Vp P'.dist]
  congr 1
  have hb := hC.2.1 (e i) (hi i)
  rw [SchwarzLemma.untiltNorm_congr_of_span_eq Vp hspan] at hb
  have hxal : Vp.v (boundaryMonomialAt D.C τ) < 1 := hC.1.2
  rw [← UN.1 (τ (D.C.coord (e i)))]
  rcases eq_or_lt_of_le (zero_le : (0 : NNReal) ≤ Vp.v (τ (D.C.coord (e i)))) with h0 | hpos
  · rw [← h0, mul_zero, nonpos_iff_eq_zero] at hb
    exact UN.2.2.2.2.2.2.1 _ _ ((UN.2.2.2.2.1 _).1 hb)
  · refine SchwarzLemma.untiltNorm_eq_of_untiltNorm_sub_lt Vp P'.dist (lt_of_le_of_lt hb ?_)
    rw [UN.1]
    calc Vp.v (boundaryMonomialAt D.C τ) * Vp.v (τ (D.C.coord (e i))) < 1 * Vp.v (τ (D.C.coord (e i))) :=
          mul_lt_mul_of_pos_right hxal hpos
      _ = _ := one_mul _

end BoundaryMonomialIdeal

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
