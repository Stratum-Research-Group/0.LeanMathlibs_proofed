import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundingFrameRestriction
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem coordinate_pos (L : CommutativeAlgebraHypotheses k) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.space) : 0 < u.v D.lam := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.2.2
  exact toFun_pos_of_mem_monomials L D.B.pp hR₀ (dominates_refl _) (mem_monomials_pullback_of_mem_monomials L D.B hR₀ (D.lam_mono R₀ hR₀)) (mem_tube_singleton_of_hasCenter hu hc)

theorem idealNorm_coordinate_le_of_log_le (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube)
    (hle : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1)) :
    D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1) := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.1.2.2
  rw [show D.B.idealNorm (principalIdeal D.lam) u = u.v D.lam from idealNorm_principalIdeal L D.B.F.var hR₀ hc (D.lam_mono R₀ hR₀).1]
  have h1 : D.B.idealNorm D.B.F.π u = Real.exp (-1) := hu.2
  rw [h1, ← Real.exp_nat_mul]
  have h2 := (Real.log_le_iff_le_exp (D.coordinate_pos L hu.1)).1 hle
  refine h2.trans (le_of_eq ?_)
  congr 1
  push_cast
  ring

theorem exists_lift_of_isDominatedAt_restriction (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) (ht : A.IsStable t) (hW : A.IsStable W)
    {σ : IdealSheaf k D.frameWithBallChain.K}
    (hσspec : ∀ w ∈ D.frameWithBallChain.F.normalizedTube, (D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding w - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal w ≤ -((D.M₀ : ℝ) + 1) →
      D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal w ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding w ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal w) →
      D.frameWithBallChain.IsDominatedAt σ D.frameWithBallChain.oneIdeal w ∧ (D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding w - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal w ≤ -((D.M₀ : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal w))
    {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube) {z : A.Point} (hz : IsRestriction D.i u z) (hsee : A.IsDominatedAt t A.oneIdeal z)
    (hkey : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) → A.HasBallRadius t W z) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.space ∧ u' ∈ D.Cf.tube D.Cf.X ∧ 0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧
      u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧ IsLogRegularAtCenter D.B.F D.pullbackTargetIdeal u ∧ IsLogRegularAtCenter D.B.F D.s u ∧ IsLogRegularAtCenter D.B.F D.s' u ∧
      D.B.IsEquivalentAt D.pullbackTargetIdeal D.s u ∧ D.B.IsEquivalentAt D.s D.s' u ∧ D.frameWithBallChain.IsDominatedAt σ D.frameWithBallChain.oneIdeal u' ∧
      (Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal u' ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u') := by
  have hu1 := hu.1
  have hzt : z ∈ A.F.tube A.space := mem_tube_of_isRestriction Fm D.cube hu1 hz
  have hgt := isLogRegularAtCenter_of_isDominatedAt_oneIdeal C ht hzt hsee
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu1 z hz hgt
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  obtain ⟨y, hy⟩ := exists_isCenterOnModel C qsB hu1
  have goody := isLogRegular_of_isCenterOnModel C qsB hu1 cg.1 hy
  obtain ⟨ys, hys⟩ := exists_isCenterOnModel C qs hu1
  obtain ⟨y', hy'⟩ := exists_isCenterOnModel C qs' hu1
  have r1 := D.lref₁ u hu1 y ys hy hys
  have g1 := C.lb.good D.B.pp qsB qs hu1 hy hys goody (r1.2 goody)
  have r2 := D.lref₂ u hu1 ys y' hys hy'
  have g2 := C.lb.good D.B.pp qs qs' hu1 hys hy' g1.1 (r2.2 g1.1)
  have hgs : IsLogRegularAtCenter D.B.F D.s u := ⟨ys, hys, g1.1⟩
  obtain ⟨u', hr', hu'B, hu'C, hu'L, hT0, hT1, hTeq, hlg⟩ := D.exists_point_roundingFrame_isRestriction L Fm C h4 hu hgs hys g1.1 hy' r2.1
  have keyz : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) →
      ∃ zc, IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc ∧ IsLogRegular D.B'.boundaryIdeal zc ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u' := by
    intro hle
    have hrho := hkey hle
    obtain ⟨ys₂, y'₂, x3, hys₂, gys₂, hy'₂, -, dy₂, hx3, gx3, d3, hEqW, -, -, hx3x⟩ :=
      D.exists_isLogRegular_center_chain L Fm C ht hW hu1 hz hrho hsee
    have hlu := D.idealNorm_coordinate_le_of_log_le L C hu hle
    obtain ⟨ga, gc, gs', hga, hgc, hgs', -, htb⟩ := D.exists_isGeneratedByMonomials_numeratorIdeal_scaledIdeal L Fm C hW hu1 hlu hys₂ gys₂ hy'₂ dy₂ hx3 d3
    obtain ⟨gb, hgb⟩ := D.exists_isGeneratedByMonomials_denominatorIdeal L Fm C ht hW hu1 hz hrho hsee hys₂ gys₂ hy'₂ dy₂ hx3 hx3x hga htb
    exact D.exists_isLogRegular_center_roundedIdeal L Fm C h4 ht hW hu1 hlu cg.1 hys₂ gys₂ hy'₂ dy₂ hx3 gx3 hEqW hga hgb hgc hgs' hu'B hu'C hr'
  have hyp : D.frameWithBallChain.logIdealNorm D.coordinateIdealOnRounding u' - D.frameWithBallChain.logIdealNorm D.frameWithBallChain.oneIdeal u' ≤ -((D.M₀ : ℝ) + 1) →
      D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding u' ∧ D.frameWithBallChain.IsDominatedAt D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal u' := by
    intro hle
    rw [hlg] at hle
    obtain ⟨zc, hzRI, gz, -⟩ := keyz hle
    have so := D.isDominatedAt_oneIdeal_and_coordinateIdealOnRounding L Fm C h4 hu'C hzRI gz
    exact ⟨so.1, so.2, so.1⟩
  have hE := hσspec u' hu'L hyp
  refine ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, cg.1, hgs, ⟨y', hy', g2.1⟩, g1.2.1, g2.2.1, hE.1,
    fun hle2 => ?_⟩
  have hle1 : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) := by linarith
  obtain ⟨zc, -, -, hEz⟩ := keyz hle1
  exact ⟨hE.2 (by rw [hlg]; exact hle2), hEz⟩
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
