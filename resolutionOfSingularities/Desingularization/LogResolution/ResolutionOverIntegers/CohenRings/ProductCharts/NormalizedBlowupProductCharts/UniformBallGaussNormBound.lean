import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.EvalPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.LogCoordinateApproximation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
namespace ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : PerfectCompleteValuation p O)
  [IsDomain O] {kb K : Type u} [Field kb] [Field K] [Algebra kb K]
  {π : IdealSheaf kb K} {R : Subalgebra kb K} (C : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LogCoordinates R (π R)) (τT : K →ₐ[(⊥ : Subfield kb)] MvPowerSeries (TaylorVars C) K)
  (h0 : ∀ f, constantCoeff (τT f) = f) (hco : ∀ f ∈ R, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.HasCoeffsIn (R : Set K) (τT f))
  (hT : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsLogTaylorTranslation C 1 τT)
  {z : TiltPoint Vp kb K} {ζ : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} (hzζ : LiesOverSeminormPoint z ζ) (hc : ζ.HasCenterOn R)
  (ψ : R →+* FractionRing O) (hψ : IsUnitBallPoint Vp π R z ψ)
  (hmz : ∀ m ∈ boundaryMonoid π R, z.seminorm m ≠ 0) (hπR : π R ⊆ (R : Set K))

include hT in
theorem eq_evalResidueExpansion_of_isPowerSeriesEval [CharP K p] (ev : MvPowerSeries (Fin (numVars C)) O →+* O)
    (hev : IsPowerSeriesEval Vp (evalPointFin Vp C hzζ hc ψ hψ hmz hπR) ev) : ψ = evalResidueExpansion Vp C τT h0 hco hzζ hc ev := by
  have key : toIntegralHom Vp hzζ hc ψ hψ = ev.comp (residueExpansion Vp C τT h0 hco hzζ hc) := by
    refine ringHom_eq_of_close_of_eq_on_logCoordinates p O Vp kb K R (π R) C _ _ ?_ (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_) (fun f hf => ?_)
    · obtain ⟨hR, ϖ, hϖ, -, -, hn, -⟩ := id hψ
      refine ⟨max (Vp.v ϖ) (Finset.univ.sup fun i => Vp.v (evalPointFin Vp C hzζ hc ψ hψ hmz hπR i)),
        max_lt hϖ (sup_v_lt_one Vp _ (v_evalPointFin_lt_one Vp C hzζ hc ψ hψ hmz hπR)), fun f => ?_⟩
      rw [← ExistsChartFormOfTiltPoint.norm_algebraMap Vp, map_sub, algebraMap_toIntegralHom]
      have h2 := fractionNorm_evalResidueExpansion_sub_le Vp C τT h0 hco hzζ hc _ ev hev f 1 le_rfl (fun _ => Vp.le_one _)
      rw [one_mul] at h2
      have := fractionNorm_sub_le_max Vp (ψ f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩)
        (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩)
      rw [sub_sub_sub_cancel_right] at this
      exact this.trans (max_le_max (by exact_mod_cast hn f) h2)
    · rw [← ExistsChartFormOfTiltPoint.norm_algebraMap Vp, algebraMap_toIntegralHom]
      have hv : z.seminorm f < 1 := by rw [← hzζ.2]; exact ((hc.2 f f.2).2).2 hf
      rw [seminorm_eq_fractionNorm_of_mem Vp _ (le_support_of_liesOverSeminormPoint Vp hzζ hc f.2)] at hv
      have := fractionNorm_add_le_max Vp (ψ f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩)
      rw [sub_add_cancel] at this
      exact lt_of_le_of_lt this (max_lt (by exact_mod_cast (IsUnitBallPoint.fractionNorm_sub_residueMap_lt_one Vp hψ) f) (by exact_mod_cast hv))
    · obtain ⟨q, hq, -, hfq⟩ := hf
      obtain rfl : f = ⟨laurentMonomial C q, laurentMonomial_mem C hq⟩ := Subtype.ext hfq
      apply ExistsChartFormOfTiltPoint.inj
      rw [algebraMap_toIntegralHom]
      exact apply_laurentMonomial_eq_evalResidueExpansion Vp C τT h0 hco hT hzζ hc ψ hψ hmz hπR ev hev hq
    · obtain ⟨j, hj⟩ := hf
      obtain rfl : f = ⟨C.y j, freeParams_mem C j⟩ := Subtype.ext hj
      apply ExistsChartFormOfTiltPoint.inj
      rw [algebraMap_toIntegralHom]
      exact apply_freeParams_eq_evalResidueExpansion Vp C τT h0 hco hT hzζ hc ψ hψ hmz hπR ev hev j
    · obtain ⟨k, hk⟩ := hf
      obtain rfl : f = ⟨C.W k, residueBasisLift_mem C k⟩ := Subtype.ext hk
      apply ExistsChartFormOfTiltPoint.inj
      rw [algebraMap_toIntegralHom]
      exact apply_residueBasisLift_eq_evalResidueExpansion Vp C τT h0 hco hT hzζ hc ψ hψ hmz hπR ev hev k
  ext f
  rw [← algebraMap_toIntegralHom Vp hzζ hc ψ hψ f, key]
  rfl

end ResidueExpansion

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity MvPowerSeries NNReal Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm.ResidueExpansion

universe u

theorem uniformBallGaussNormBound_of_taylorMapPreservesMonomialDivisors (kb : Type u) [Field kb] (hTaylorMapPreservesMonomialDivisors : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorMapPreservesMonomialDivisors kb) : UniformBallGaussNormBound kb := by
  intro p _ O _ _ _ _ Vp K _ _ π R C τT z ζ hpt h0 hT hco hzζ hc hπR hmz hϖ
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap kb K).injective p
  have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.isDomain Vp
  refine ⟨fun ψ hψ f => ?_, fun f c hbd => ?_⟩
  · obtain ⟨ev, hev⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval Vp _ (v_evalPointFin_lt_one Vp C hzζ hc ψ hψ hmz hπR)
    rw [eq_evalResidueExpansion_of_isPowerSeriesEval Vp C τT h0 hco hT hzζ hc ψ hψ hmz hπR ev hev]
    have hnorm : fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f) =
        Vp.v (ev (residueExpansion Vp C τT h0 hco hzζ hc f)) := ExistsChartFormOfTiltPoint.norm_algebraMap Vp _
    have hle : (Vp.v (ev (residueExpansion Vp C τT h0 hco hzζ hc f)) : ℝ) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) :=
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.v_le_of_v_coeff_le_real Vp ev hev.2.1 _ _ (v_coeff_residueExpansion_le_gaussNorm Vp C τT h0 hco hzζ hc f)
    refine ⟨by rw [hnorm]; exact hle, fun hg => ?_⟩
    have hg0 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm.ResidueExpansion.gaussNorm_nonneg C τT hco hc f
    have hζz : ζ.v f = (fractionNorm Vp (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) : ℝ) := by
      rw [hzζ.2]; exact seminorm_eq_fractionNorm_of_mem Vp _ _
    rcases eq_or_lt_of_le hg0 with h | hpos
    · have h1 : (fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f) : ℝ) ≤ 0 := by rw [hnorm, h]; exact hle
      have h2 : ζ.v f ≤ 0 := by
        have := le_ciSup (bddAbove_range_toFun_coeff C τT hco hc f) 0
        rw [coeff_zero_eq_constantCoeff_apply, h0] at this
        rw [h]; exact this
      exact le_antisymm (h1.trans (ζ.nonneg f)) (h2.trans (by exact_mod_cast zero_le))
    · let s : ℝ≥0 := ⟨Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f), hg0⟩
      have hs1 : s ≤ 1 := by
        show Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm ζ (τT f) ≤ 1
        exact hg.trans (hc.2 f f.2).1
      have hsub := fractionNorm_evalResidueExpansion_sub_le Vp C τT h0 hco hzζ hc _ ev hev f s hs1
        (fun x => by have := v_coeff_residueExpansion_le_gaussNorm Vp C τT h0 hco hzζ hc f x; exact_mod_cast this)
      have hsup := sup_v_lt_one Vp _ (v_evalPointFin_lt_one Vp C hzζ hc ψ hψ hmz hπR)
      have hlt : fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f - z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) <
          fractionNorm Vp (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) := by
        have h3 : (s : ℝ) * (Finset.univ.sup fun i => Vp.v (evalPointFin Vp C hzζ hc ψ hψ hmz hπR i) : ℝ≥0) < s :=
          mul_lt_of_lt_one_right hpos (by exact_mod_cast hsup)
        have h4 : (s : ℝ) ≤ fractionNorm Vp (z.η ⟨f, le_support_of_liesOverSeminormPoint Vp hzζ hc f.2⟩) := by rw [← hζz]; exact hg
        have h5 := lt_of_lt_of_le (lt_of_le_of_lt (by exact_mod_cast hsub) h3) h4
        exact_mod_cast h5
      rw [fractionNorm_eq_of_sub_lt Vp hlt, hζz]
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hx⟩ := exists_lt_v_coeff_residueExpansion_of_lt_gaussNorm Vp C τT h0 hco hzζ hc f c hlt
    obtain ⟨a, ha, hgen⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_lt_v_of_isPowerSeriesEval Vp _ x c hx
    obtain ⟨ev, hev⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GaussNormEqSupOpenMoves.exists_isPowerSeriesEval Vp a ha
    have hU := isUnitBallPoint_evalResidueExpansion Vp hTaylorMapPreservesMonomialDivisors C τT h0 hco hT hzζ hc hpt hmz hϖ a ha ev hev
    have h1 := hbd _ hU
    have h2 := hgen ev hev
    have : fractionNorm Vp (evalResidueExpansion Vp C τT h0 hco hzζ hc ev f) = Vp.v (ev (residueExpansion Vp C τT h0 hco hzζ hc f)) :=
      ExistsChartFormOfTiltPoint.norm_algebraMap Vp _
    rw [this] at h1
    linarith

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.UnitBallGaussNorm
