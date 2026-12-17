import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.LogBlowupChainCenters
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint vk K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simpa using w.one
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

section
variable (L : AlgebraicLemmas vk) (B : LocalizedFrame vk) {w : B.Point} (hw : w ∈ B.F.tube B.variety)
include L hw
theorem idealNorm_idealMul {I J : IdealSheaf vk B.K} (hI : B.IsStableIdeal I) (hJ : B.IsStableIdeal J) : B.idealNorm (idealMul I J) w = B.idealNorm I w * B.idealNorm J w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).1
theorem idealNorm_idealAdd {I J : IdealSheaf vk B.K} (hI : B.IsStableIdeal I) (hJ : B.IsStableIdeal J) : B.idealNorm (idealAdd I J) w = max (B.idealNorm I w) (B.idealNorm J w) :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).2.1
theorem idealNorm_idealPow {I : IdealSheaf vk B.K} (hI : B.IsStableIdeal I) (n : ℕ) : B.idealNorm (idealPow I n) w = B.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.1 n
theorem idealNorm_nonneg {I : IdealSheaf vk B.K} (hI : B.IsStableIdeal I) : 0 ≤ B.idealNorm I w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.1
theorem idealNorm_le_one {I : IdealSheaf vk B.K} (hI : B.IsStableIdeal I) : B.idealNorm I w ≤ 1 :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.2.1
end

theorem idealNorm_pos (C : LogTaylorCalculus vk) (B : LocalizedFrame vk) {w : B.Point} (hw : w ∈ B.F.tube B.variety) {s J : IdealSheaf vk B.K} (hs : B.IsStableIdeal s)
    (hJ : B.IsStableIdeal J) (hg : HasLogCoordinatesAtCenter B.F s w) : 0 < B.idealNorm J w :=
  ((C.num _ _ B.F s J hs.1 hJ.1 w hw).2 hg).2.1

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)

theorem idealNorm_eq_of_commonCoordinate_small (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hW : A.IsStableIdeal W) {w : D.B.Point} (hw : w ∈ D.B.F.tube D.B.variety)
    (hg : HasLogCoordinatesAtCenter D.B.F D.s w) (hl : D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1)) :
    D.B.idealNorm D.shiftedIdeal w = D.B.idealNorm D.B.F.π w ∧ 0 ≤ D.normRatio w ∧ D.normRatio w ≤ 1 ∧ supNormOnBall D.B.F D.s D.pulledWallIdeal (D.normRatio w) w = D.B.idealNorm D.pulledWallIdeal w ∧
    D.B.idealNorm D.c w = D.B.idealNorm D.pulledWallIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) ∧
    D.B.idealNorm D.a w = D.B.idealNorm D.pulledWallIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) ∧
    D.B.idealNorm D.twistedWallIdeal w = D.B.idealNorm D.c w := by
  have sπ := isStableIdeal_boundaryIdeal C D.B
  have sW := D.isStableIdeal_pulledWallIdeal Fm hW
  have hπpos : 0 < D.B.idealNorm D.B.F.π w := idealNorm_pos C D.B hw D.st_s sπ hg
  have hπ1 := idealNorm_le_one L D.B hw sπ
  have hl0 := idealNorm_nonneg L D.B hw D.lam_st
  have hg2 : D.B.idealNorm D.shiftedIdeal w = D.B.idealNorm D.B.F.π w := by
    rw [idealNorm_idealAdd L D.B hw D.lam_st sπ]
    exact max_eq_right (hl.trans (pow_le_of_le_one hπpos.le hπ1 (Nat.succ_ne_zero _)))
  obtain ⟨wA, hwA, -, hπeq, hJeq, -⟩ := (Fm.cube_properties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw
  have hsW : D.B.idealNorm D.B.F.π w ^ D.M₀ ≤ D.B.idealNorm D.pulledWallIdeal w := by
    rw [hπeq, hJeq W hW.1.1]; exact D.hM₀ wA hwA
  have ht0 : D.normRatio w = D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.B.F.π w := by
    show D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.shiftedIdeal w = _
    rw [hg2]
  have ht0le : D.normRatio w ≤ D.B.idealNorm D.B.F.π w ^ D.M₀ := by
    rw [ht0, div_le_iff₀ hπpos, ← pow_succ]; exact hl
  have ht00 : 0 ≤ D.normRatio w := by rw [ht0]; exact div_nonneg hl0 hπpos.le
  have ht01 : D.normRatio w ≤ 1 := ht0le.trans (pow_le_one₀ hπpos.le hπ1)
  have hBs : supNormOnBall D.B.F D.s D.pulledWallIdeal (D.normRatio w) w = D.B.idealNorm D.pulledWallIdeal w :=
    supNormOnBall_eq_idealNorm_of_le C D.st_s.1 sW.1 hw hg ht00 (ht0le.trans hsW) ht01
  obtain ⟨hc, ha, -⟩ := D.spec w hw hg
  have hc' : D.B.idealNorm D.c w = D.B.idealNorm D.pulledWallIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) := by
    rw [hc, ← hg2]; exact congrArg (· * _) hBs
  have ha' : D.B.idealNorm D.a w = D.B.idealNorm D.pulledWallIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) := by
    rw [ha, ← hg2]; exact congrArg (fun x => x ^ D.M * _) hBs
  refine ⟨hg2, ht00, ht01, hBs, hc', ha', ?_⟩
  rw [hc', idealNorm_idealMul L D.B hw sW (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ (D.isStableIdeal_shiftedIdeal C) _)),
    idealNorm_idealMul L D.B hw (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ (D.isStableIdeal_shiftedIdeal C) _), idealNorm_idealPow L D.B hw D.st_s,
    idealNorm_idealPow L D.B hw (D.isStableIdeal_shiftedIdeal C), hg2]
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
