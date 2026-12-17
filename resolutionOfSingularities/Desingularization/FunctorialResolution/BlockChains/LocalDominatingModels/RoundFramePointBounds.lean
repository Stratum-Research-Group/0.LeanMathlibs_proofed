import Desingularization.SemistableReduction.LocalDominatingModels.RoundFramePointBounds
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundFramePointOverLink
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.commonValue_pos (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space) : 0 < u.v D.lam := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.2.2
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.toFun_pos_of_mem_monomials L D.B.pp hR₀ (dominates_refl _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_monomials_pullback_of_mem_monomials L D.B hR₀ (D.lam_mono R₀ hR₀)) (mem_tube_singleton_of_hasCenter hu hc)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.idealNorm_commonValue_le_of_log_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {u : D.B.Point} (hu : u ∈ D.B.F.link)
    (hle : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1)) :
    D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1) := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.1.2.2
  rw [show D.B.idealNorm (principalIdeal D.lam) u = u.v D.lam from _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_principalIdeal_eq_toFun L D.B.F.var hR₀ hc (D.lam_mono R₀ hR₀).1]
  have h1 : D.B.idealNorm D.B.F.π u = Real.exp (-1) := hu.2
  rw [h1, ← Real.exp_nat_mul]
  have := (Real.log_le_iff_le_exp (D.commonValue_pos L hu.1)).1 hle
  refine this.trans (le_of_eq ?_)
  congr 1; push_cast; ring

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_roundFrame_point_boundsMutually (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) (ht : A.IsStable t) (hW : A.IsStable W)
    {σ : Desingularization.LogRegularModels.IdealSheaf k D.roundFrameBallChain.K}
    (hσspec : ∀ w ∈ D.roundFrameBallChain.F.link, (D.roundFrameBallChain.logNorm D.pullbackCommonValueIdeal w - D.roundFrameBallChain.logNorm D.roundFrameBallChain.unitIdeal w ≤ -((D.M₀ : ℝ) + 1) →
      D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal w ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.pullbackCommonValueIdeal w ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal w) →
      D.roundFrameBallChain.ModelBoundsTaylorNorm σ D.roundFrameBallChain.unitIdeal w ∧ (D.roundFrameBallChain.logNorm D.pullbackCommonValueIdeal w - D.roundFrameBallChain.logNorm D.roundFrameBallChain.unitIdeal w ≤ -((D.M₀ : ℝ) + 2) → D.roundFrameBallChain.BoundsMutually σ D.roundFrameBallChain.unitIdeal w))
    {u : D.B.Point} (hu : u ∈ D.B.F.link) {z : A.Point} (hz : IsRestriction D.i u z) (hsee : A.ModelBoundsTaylorNorm t A.unitIdeal z)
    (hkey : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) → A.HasTaylorRadiusFormula t W z) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.space ∧ u' ∈ D.Cf.tube D.Cf.X ∧ 0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧
      u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧ IsLogRegularAtCenterOnBlowup D.B.F D.pullbackOfT u ∧ IsLogRegularAtCenterOnBlowup D.B.F D.s u ∧ IsLogRegularAtCenterOnBlowup D.B.F D.s' u ∧
      D.B.BoundsMutually D.pullbackOfT D.s u ∧ D.B.BoundsMutually D.s D.s' u ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm σ D.roundFrameBallChain.unitIdeal u' ∧
      (Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 2) → D.roundFrameBallChain.BoundsMutually σ D.roundFrameBallChain.unitIdeal u' ∧ D.B'.BoundsMutually D.roundIdeal D.roundPullbackOfW u') := by
  have hu1 := hu.1
  have hzt : z ∈ A.F.tube A.space := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.mem_tube_of_isRestriction Fm D.cube hu1 hz
  have hgt := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isGoodAtCenter_of_modelBoundsTaylorNorm_unitIdeal C ht hzt hsee
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu1 z hz hgt
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  obtain ⟨y, hy⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qsB hu1
  have goody := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qsB hu1 cg.1 hy
  obtain ⟨ys, hys⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qs hu1
  obtain ⟨y', hy'⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qs' hu1
  have r1 := D.lref₁ u hu1 y ys hy hys
  have g1 := C.lb.good D.B.pp qsB qs hu1 hy hys goody (r1.2 goody)
  have r2 := D.lref₂ u hu1 ys y' hys hy'
  have g2 := C.lb.good D.B.pp qs qs' hu1 hys hy' g1.1 (r2.2 g1.1)
  have hgs : IsLogRegularAtCenterOnBlowup D.B.F D.s u := ⟨ys, hys, g1.1⟩
  obtain ⟨u', hr', hu'B, hu'C, hu'L, hT0, hT1, hTeq, hlg⟩ := D.exists_roundFrame_point_over_link L Fm C h4 hu hgs hys g1.1 hy' r2.1
  have keyz : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) →
      ∃ zc, IsCenterOnNormalizedBlowup D.B'.F D.roundIdeal u' zc ∧ Desingularization.LogRegularModels.IsLogRegular D.B'.uniformizerIdeal zc ∧ D.B'.BoundsMutually D.roundIdeal D.roundPullbackOfW u' := by
    intro hle
    have hrho := hkey hle
    obtain ⟨ys₂, y'₂, x3, hys₂, gys₂, hy'₂, -, dy₂, hx3, gx3, d3, hEqW, -, -, hx3x⟩ :=
      D.exists_isLogRegular_isModelCenter_chain L Fm C ht hW hu1 hz hrho hsee
    have hlu := D.idealNorm_commonValue_le_of_log_le L C hu hle
    obtain ⟨ga, gc, gs', hga, hgc, hgs', -, htb⟩ := D.exists_isMonomialGenerators_powerIdeal_firstPowerIdeal L Fm C hW hu1 hlu hys₂ gys₂ hy'₂ dy₂ hx3 d3
    obtain ⟨gb, hgb⟩ := D.exists_isMonomialGenerators_quotientIdeal L Fm C ht hW hu1 hz hrho hsee hys₂ gys₂ hy'₂ dy₂ hx3 hx3x hga htb
    exact D.exists_isLogRegular_isModelCenter_roundIdeal L Fm C h4 ht hW hu1 hlu cg.1 hys₂ gys₂ hy'₂ dy₂ hx3 gx3 hEqW hga hgb hgc hgs' hu'B hu'C hr'
  have hyp : D.roundFrameBallChain.logNorm D.pullbackCommonValueIdeal u' - D.roundFrameBallChain.logNorm D.roundFrameBallChain.unitIdeal u' ≤ -((D.M₀ : ℝ) + 1) →
      D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal u' ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.pullbackCommonValueIdeal u' ∧ D.roundFrameBallChain.ModelBoundsTaylorNorm D.roundFrameBallChain.unitIdeal D.roundFrameBallChain.unitIdeal u' := by
    intro hle
    rw [hlg] at hle
    obtain ⟨zc, hzRI, gz, -⟩ := keyz hle
    have so := D.modelBoundsTaylorNorm_of_isLogRegular L Fm C h4 hu'C hzRI gz
    exact ⟨so.1, so.2, so.1⟩
  have hE := hσspec u' hu'L hyp
  refine ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, cg.1, hgs, ⟨y', hy', g2.1⟩, g1.2.1, g2.2.1, hE.1, fun hle2 => ?_⟩
  have hle1 : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) := by linarith
  obtain ⟨zc, -, -, hEz⟩ := keyz hle1
  exact ⟨hE.2 (by rw [hlg]; exact hle2), hEz⟩
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
