import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CommonCoordinate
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

theorem exists_lift_mem_normalizedTube (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) {u : D.B.Point} (hu : u ∈ D.B.F.normalizedTube)
    (hgs : HasLogCoordinatesAtCenter D.B.F D.s u) {ys y' : Subalgebra vk.integer D.B.K} (hys : IsCenterOnModel D.B.F D.s u ys) (gys : HasLogCoordinates D.B.boundaryIdeal ys)
    (hy' : IsCenterOnModel D.B.F D.s' u y') (dy'ys : Dominates y' ys) :
    ∃ u', IsRestriction D.i' u' u ∧ u' ∈ D.B'.F.tube D.B'.variety ∧ u' ∈ D.Cf.tube D.Cf.X ∧ u' ∈ D.withBallChain.F.normalizedTube ∧
      0 ≤ u'.v D.T ∧ u'.v D.T ≤ 1 ∧ u'.v D.T ^ D.M * D.B.idealNorm D.b u = D.B.idealNorm D.a u ∧
      D.withBallChain.logNorm D.pulledCommonCoordinateIdeal u' - D.withBallChain.logNorm D.withBallChain.unitIdeal u' = Real.log (u.v D.lam) := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingModels D.twistedWallIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have hu1 := hu.1
  have hwV : u ∈ D.B.F.tube D.dominatingModels := ⟨hu1.1, hu1.2.1, y', ⟨hy'.1, ys, hys.1, gys, dy'ys⟩, hy'.2⟩
  have hnb := idealNorm_pos C D.B hu1 D.st_s D.st_b hgs
  have hnb1 := idealNorm_le_one L D.B hu1 D.st_b
  have hna0 := idealNorm_nonneg L D.B hu1 D.st_a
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
  have cf' := Fm.cube_properties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  obtain ⟨u', hu'B, hr', hT⟩ := cf'.2.2.2.2.2.2.2.1 u hu1 (fun _ => Λ) (fun _ => ⟨hπN, hΛ1⟩)
  have hT' : u'.v D.T = Λ := hT ()
  have hu'C : u' ∈ D.Cf.tube D.Cf.X := (rt.2.2.1 u').2 ⟨u, hwV, hu'B, hu1, hr', by rw [hT']; exact hΛeq⟩
  have hu'L : u' ∈ D.withBallChain.F.normalizedTube := by
    show u' ∈ D.Cf.normalizedTube
    rw [rt.2.1]
    refine ⟨⟨hu'B, ?_⟩, hu'C⟩
    have := (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').1
    exact this.trans hu.2
  refine ⟨u', hr', hu'B, hu'C, hu'L, hT' ▸ hΛ0, hT' ▸ hΛ1, by rw [hT']; exact hΛeq, ?_⟩
  obtain ⟨zc, hzc, hczc⟩ := hu'C.2.2
  have q1 := (isStableIdeal_unitIdeal C D.withBallChain).1
  have hone : D.withBallChain.idealNorm D.withBallChain.unitIdeal u' = 1 :=
    ((L.valuation_point.norm_ops D.Cf.var q1.1 q1.1 ⟨zc, hzc, hczc⟩).2.2.2.2.2.2 zc hzc hczc).2 (one_mem zc)
  have hψ : D.withBallChain.idealNorm D.pulledCommonCoordinateIdeal u' = u.v D.lam := by
    show idealNorm D.Cf.X (pullback D.B'.variety (pullbackIdeal D.i' D.B.variety (principalIdeal D.lam))) u' = _
    rw [rt.2.2.2.2.1 _ (D.isStableIdeal_pullbackIdeal Fm D.lam_st).1 u' hu'C, (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2 _ D.lam_st.1.1]
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    exact idealNorm_principalIdeal L D.B.F.var hR₀ hcR₀ (D.lam_mono R₀ hR₀).1
  show Real.log (D.withBallChain.idealNorm D.pulledCommonCoordinateIdeal u') - Real.log (D.withBallChain.idealNorm D.withBallChain.unitIdeal u') = _
  rw [hone, hψ, Real.log_one, sub_zero]
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
