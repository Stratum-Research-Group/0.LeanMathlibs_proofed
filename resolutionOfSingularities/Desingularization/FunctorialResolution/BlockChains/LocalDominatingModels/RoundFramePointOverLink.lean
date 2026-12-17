import Desingularization.SemistableReduction.LocalDominatingModels.RoundFramePointOverLink
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.CommonValuePullback
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_roundFrame_point_over_link (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) {u : D.B.Point} (hu : u ∈ D.B.F.link)
    (hgs : IsLogRegularAtCenterOnBlowup D.B.F D.s u) {ys y' : Subalgebra k D.B.K} (hys : IsCenterOnNormalizedBlowup D.B.F D.s u ys) (gys : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal ys)
    (hy' : IsCenterOnNormalizedBlowup D.B.F D.s' u y') (dy'ys : Desingularization.LogRegularModels.Dominates y' ys) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.space ∧ u' ∈ D.Cf.tube D.Cf.X ∧ u' ∈ D.roundFrameBallChain.F.link ∧
      0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧ u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧
      D.roundFrameBallChain.logNorm D.pullbackCommonValueIdeal u' - D.roundFrameBallChain.logNorm D.roundFrameBallChain.unitIdeal u' = Real.log (u.v D.lam) := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.centerSpace D.weightedIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hu1 := hu.1
  have hwV : u ∈ D.B.F.tube D.centerSpace := ⟨hu1.1, hu1.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hy'.2⟩
  have hnb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_pos_of_isGoodAtCenter C D.B hu1 D.st_s D.st_b hgs
  have hnb1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_le_one L D.B hu1 D.st_b
  have hna0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_nonneg L D.B hu1 D.st_a
  set Λ := (D.B.idealNorm D.a u / D.B.idealNorm D.b u) ^ ((D.M : ℝ)⁻¹) with hΛdef
  have hΛ0 : 0 ≤ Λ := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
  have hΛM : Λ ^ D.M = D.B.idealNorm D.a u / D.B.idealNorm D.b u :=
    Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne'
  have hΛeq : Λ ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u := by rw [hΛM, div_mul_cancel₀ _ hnb.ne']
  have hΛ1 : Λ ≤ 1 := (D.rad.num u hwV Λ hΛ0 hΛeq).1
  have hπN : D.B.idealNorm D.B.F.π u ^ D.N' ≤ Λ :=
    calc D.B.idealNorm D.B.F.π u ^ D.N' ≤ D.B.idealNorm D.a u := D.hN' u hu1
      _ ≤ D.B.idealNorm D.a u / D.B.idealNorm D.b u := le_div_self hna0 hnb hnb1
      _ = Λ ^ D.M := hΛM.symm
      _ ≤ Λ := pow_le_of_le_one hΛ0 hΛ1 D.M_pos.ne'
  have cf' := Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  obtain ⟨u', hu'B, hr', hT⟩ := cf'.2.2.2.2.2.2.2.1 u hu1 (fun _ => Λ) (fun _ => ⟨hπN, hΛ1⟩)
  have hT' : u'.v D.T = Λ := hT ()
  have hu'C : u' ∈ D.Cf.tube D.Cf.X := (rt.2.2.1 u').2 ⟨u, hwV, hu'B, hu1, hr', by rw [hT']; exact hΛeq⟩
  have hu'L : u' ∈ D.roundFrameBallChain.F.link := by
    show u' ∈ D.Cf.link
    rw [rt.2.1]
    refine ⟨⟨hu'B, ?_⟩, hu'C⟩
    have := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_eq_of_isCube Fm D.cube' hu'B hr').1
    exact this.trans hu.2
  refine ⟨u', hr', hu'B, hu'C, hu'L, hT' ▸ hΛ0, hT' ▸ hΛ1, by rw [hT']; exact hΛeq, ?_⟩
  obtain ⟨zc, hzc, hczc⟩ := hu'C.2.2
  have q1 := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_unitIdeal C D.roundFrameBallChain).1
  have hone : D.roundFrameBallChain.idealNorm D.roundFrameBallChain.unitIdeal u' = 1 :=
    ((L.valuation_point.norm_ops D.Cf.var q1.1 q1.1 ⟨zc, hzc, hczc⟩).2.2.2.2.2.2 zc hzc hczc).2 (one_mem zc)
  have hψ : D.roundFrameBallChain.idealNorm D.pullbackCommonValueIdeal u' = u.v D.lam := by
    show Desingularization.LogRegularModels.idealNorm D.Cf.X (Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space (principalIdeal D.lam))) u' = _
    rw [rt.2.2.2.2.1 _ (D.isStable_pullAlong Fm D.lam_st).1 u' hu'C, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2 _ D.lam_st.1.1]
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_principalIdeal_eq_toFun L D.B.F.var hR₀ hcR₀ (D.lam_mono R₀ hR₀).1
  show Real.log (D.roundFrameBallChain.idealNorm D.pullbackCommonValueIdeal u') - Real.log (D.roundFrameBallChain.idealNorm D.roundFrameBallChain.unitIdeal u') = _
  rw [hone, hψ, Real.log_one, sub_zero]
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
