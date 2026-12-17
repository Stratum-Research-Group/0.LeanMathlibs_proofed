import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedTubeLift
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

theorem commonCoordinate_pos (L : AlgebraicLemmas vk) {u : D.B.Point} (hu : u ∈ D.B.F.tube D.B.variety) : 0 < u.v D.lam := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.2.2
  exact toFun_pos_of_mem_monomials L D.B.pp hR₀ (dominates_refl _) (mem_monomials_pullback_of_mem_monomials L D.B hR₀ (D.lam_mono R₀ hR₀)) (mem_tube_singleton_of_hasCenter hu hc)

theorem idealNorm_commonCoordinate_le_boundary_pow (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube)
    (hle : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1)) :
    D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1) := by
  obtain ⟨R₀, hR₀, hc⟩ := hu.1.2.2
  rw [show D.B.idealNorm (principalIdeal D.lam) u = u.v D.lam from idealNorm_principalIdeal L D.B.F.var hR₀ hc (D.lam_mono R₀ hR₀).1]
  have h1 : D.B.idealNorm D.B.F.π u = Real.exp (-1) := hu.2
  rw [h1, ← Real.exp_nat_mul]
  have := (Real.log_le_iff_le_exp (D.commonCoordinate_pos L hu.1)).1 hle
  refine this.trans (le_of_eq ?_)
  congr 1; push_cast; ring

theorem exists_lift_of_boundsIdealAt_restriction (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W)
    {σ : IdealSheaf vk D.withBallChain.K}
    (hσspec : ∀ w ∈ D.withBallChain.F.normalizedTube, (D.withBallChain.logNorm D.pulledCommonCoordinateIdeal w - D.withBallChain.logNorm D.withBallChain.unitIdeal w ≤ -((D.M₀ : ℝ) + 1) →
      D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.withBallChain.unitIdeal w ∧ D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.pulledCommonCoordinateIdeal w ∧ D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.withBallChain.unitIdeal w) →
      D.withBallChain.BoundsIdealAt σ D.withBallChain.unitIdeal w ∧ (D.withBallChain.logNorm D.pulledCommonCoordinateIdeal w - D.withBallChain.logNorm D.withBallChain.unitIdeal w ≤ -((D.M₀ : ℝ) + 2) → D.withBallChain.EquivalentAt σ D.withBallChain.unitIdeal w))
    {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube) {z : A.Point} (hz : IsRestriction D.i u z) (hsee : A.BoundsIdealAt t A.unitIdeal z)
    (hkey : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) → A.BallRadiusIsMonomialRoot t W z) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.variety ∧ u' ∈ D.Cf.tube D.Cf.X ∧ 0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧
      u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧ HasLogCoordinatesAtCenter D.B.F D.pulledCenterIdeal u ∧ HasLogCoordinatesAtCenter D.B.F D.s u ∧ HasLogCoordinatesAtCenter D.B.F D.s' u ∧
      D.B.EquivalentAt D.pulledCenterIdeal D.s u ∧ D.B.EquivalentAt D.s D.s' u ∧ D.withBallChain.BoundsIdealAt σ D.withBallChain.unitIdeal u' ∧
      (Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 2) → D.withBallChain.EquivalentAt σ D.withBallChain.unitIdeal u' ∧ D.B'.EquivalentAt D.roundingIdeal D.roundedWallIdeal u') := by
  have hu1 := hu.1
  have hzt : z ∈ A.F.tube A.variety := mem_tube_of_isRestriction Fm D.cube hu1 hz
  have hgt := hasLogCoordinatesAtCenter_of_boundsIdealAt_unitIdeal C ht hzt hsee
  have cg := Fm.cubeGood A D.B D.i D.ι D.v _ D.cube t ht.1 u hu1 z hz hgt
  have qsB := (D.isStableIdeal_pulledCenterIdeal Fm ht).1
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  obtain ⟨y, hy⟩ := exists_isCenterOnModel C qsB hu1
  have goody := hasLogCoordinates_of_isCenterOnModel C qsB hu1 cg.1 hy
  obtain ⟨ys, hys⟩ := exists_isCenterOnModel C qs hu1
  obtain ⟨y', hy'⟩ := exists_isCenterOnModel C qs' hu1
  have r1 := D.lref₁ u hu1 y ys hy hys
  have g1 := C.lb.good D.B.pp qsB qs hu1 hy hys goody (r1.2 goody)
  have r2 := D.lref₂ u hu1 ys y' hys hy'
  have g2 := C.lb.good D.B.pp qs qs' hu1 hys hy' g1.1 (r2.2 g1.1)
  have hgs : HasLogCoordinatesAtCenter D.B.F D.s u := ⟨ys, hys, g1.1⟩
  obtain ⟨u', hr', hu'B, hu'C, hu'L, hT0, hT1, hTeq, hlg⟩ := D.exists_lift_mem_normalizedTube L Fm C h4 hu hgs hys g1.1 hy' r2.1
  have keyz : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) →
      ∃ zc, IsCenterOnModel D.B'.F D.roundingIdeal u' zc ∧ HasLogCoordinates D.B'.boundaryIdeal zc ∧ D.B'.EquivalentAt D.roundingIdeal D.roundedWallIdeal u' := by
    intro hle
    have hrho := hkey hle
    obtain ⟨ys₂, y'₂, x3, hys₂, gys₂, hy'₂, -, dy₂, hx3, gx3, d3, hEqW, -, -, hx3x⟩ :=
      D.exists_logBlowup_chain_centers L Fm C ht hW hu1 hz hrho hsee
    have hlu := D.idealNorm_commonCoordinate_le_boundary_pow L C hu hle
    obtain ⟨ga, gc, gs', hga, hgc, hgs', -, htb⟩ := D.exists_radicand_root_isGeneratedByMonomialsAt L Fm C hW hu1 hlu hys₂ gys₂ hy'₂ dy₂ hx3 d3
    obtain ⟨gb, hgb⟩ := D.exists_isGeneratedByMonomialsAt_of_radicand_monomial L Fm C ht hW hu1 hz hrho hsee hys₂ gys₂ hy'₂ dy₂ hx3 hx3x hga htb
    exact D.exists_roundingIdeal_center_hasLogCoordinates L Fm C h4 ht hW hu1 hlu cg.1 hys₂ gys₂ hy'₂ dy₂ hx3 gx3 hEqW hga hgb hgc hgs' hu'B hu'C hr'
  have hyp : D.withBallChain.logNorm D.pulledCommonCoordinateIdeal u' - D.withBallChain.logNorm D.withBallChain.unitIdeal u' ≤ -((D.M₀ : ℝ) + 1) →
      D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.withBallChain.unitIdeal u' ∧ D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.pulledCommonCoordinateIdeal u' ∧ D.withBallChain.BoundsIdealAt D.withBallChain.unitIdeal D.withBallChain.unitIdeal u' := by
    intro hle
    rw [hlg] at hle
    obtain ⟨zc, hzRI, gz, -⟩ := keyz hle
    have so := D.boundsIdealAt_pulledCommonCoordinateIdeal L Fm C h4 hu'C hzRI gz
    exact ⟨so.1, so.2, so.1⟩
  have hE := hσspec u' hu'L hyp
  refine ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, cg.1, hgs, ⟨y', hy', g2.1⟩, g1.2.1, g2.2.1, hE.1, fun hle2 => ?_⟩
  have hle1 : Real.log (u.v D.lam) ≤ -((D.M₀ : ℝ) + 1) := by linarith
  obtain ⟨zc, -, -, hEz⟩ := keyz hle1
  exact ⟨hE.2 (by rw [hlg]; exact hle2), hEz⟩
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
