import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.LogRegularCenterChain
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem toFun_pow {K : Type u} [Field K] [Algebra k K] (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) :
    ∀ n : ℕ, w.v (x ^ n) = w.v x ^ n
  | 0 => by simpa using w.one
  | n + 1 => by rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, toFun_pow w hx n, pow_succ]

section
variable (L : CommutativeAlgebraHypotheses k) (B : LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space)
include L hw

theorem idealNorm_mulIdeal {I J : IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) :
    B.idealNorm (mulIdeal I J) w = B.idealNorm I w * B.idealNorm J w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).1

theorem idealNorm_addIdeal {I J : IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) :
    B.idealNorm (addIdeal I J) w = max (B.idealNorm I w) (B.idealNorm J w) :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).2.1

theorem idealNorm_powIdeal {I : IdealSheaf k B.K} (hI : B.IsStable I) (n : ℕ) : B.idealNorm (powIdeal I n) w = B.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.1 n

theorem idealNorm_nonneg {I : IdealSheaf k B.K} (hI : B.IsStable I) : 0 ≤ B.idealNorm I w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.1

theorem idealNorm_le_one {I : IdealSheaf k B.K} (hI : B.IsStable I) : B.idealNorm I w ≤ 1 :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.2.1

end

theorem idealNorm_pos_of_isLogRegularAtCenter (C : OrderCalculus k) (B : LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space) {s J : IdealSheaf k B.K} (hs : B.IsStable s)
    (hJ : B.IsStable J) (hg : IsLogRegularAtCenter B.F s w) : 0 < B.idealNorm J w :=
  ((C.num _ _ B.F s J hs.1 hJ.1 w hw).2 hg).2.1

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

theorem idealNorm_formulas_of_coordinate_le (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hW : A.IsStable W) {w : D.B.Point} (hw : w ∈ D.B.F.tube D.B.space)
    (hg : IsLogRegularAtCenter D.B.F D.s w) (hl : D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1)) :
    D.B.idealNorm D.coordinateAddBoundaryIdeal w = D.B.idealNorm D.B.F.π w ∧ 0 ≤ D.coordinateRatio w ∧ D.coordinateRatio w ≤ 1 ∧ ballSup D.B.F D.s D.pullbackWeightIdeal (D.coordinateRatio w) w = D.B.idealNorm D.pullbackWeightIdeal w ∧
    D.B.idealNorm D.c w = D.B.idealNorm D.pullbackWeightIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) ∧
    D.B.idealNorm D.a w = D.B.idealNorm D.pullbackWeightIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) ∧
    D.B.idealNorm D.twistedPullbackWeightIdeal w = D.B.idealNorm D.c w := by
  have sπ := isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have hπpos : 0 < D.B.idealNorm D.B.F.π w := idealNorm_pos_of_isLogRegularAtCenter C D.B hw D.st_s sπ hg
  have hπ1 := idealNorm_le_one L D.B hw sπ
  have hl0 := idealNorm_nonneg L D.B hw D.lam_st
  have hg2 : D.B.idealNorm D.coordinateAddBoundaryIdeal w = D.B.idealNorm D.B.F.π w := by
    rw [idealNorm_addIdeal L D.B hw D.lam_st sπ]
    exact max_eq_right (hl.trans (pow_le_of_le_one hπpos.le hπ1 (Nat.succ_ne_zero _)))
  obtain ⟨wA, hwA, -, hπeq, hJeq, -⟩ := (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw
  have hsW : D.B.idealNorm D.B.F.π w ^ D.M₀ ≤ D.B.idealNorm D.pullbackWeightIdeal w := by
    rw [hπeq, hJeq W hW.1.1]
    exact D.hM₀ wA hwA
  have ht0 : D.coordinateRatio w = D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.B.F.π w := by
    show D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.coordinateAddBoundaryIdeal w = _
    rw [hg2]
  have ht0le : D.coordinateRatio w ≤ D.B.idealNorm D.B.F.π w ^ D.M₀ := by
    rw [ht0, div_le_iff₀ hπpos, ← pow_succ]
    exact hl
  have ht00 : 0 ≤ D.coordinateRatio w := by
    rw [ht0]
    exact div_nonneg hl0 hπpos.le
  have ht01 : D.coordinateRatio w ≤ 1 := ht0le.trans (pow_le_one₀ hπpos.le hπ1)
  have hBs : ballSup D.B.F D.s D.pullbackWeightIdeal (D.coordinateRatio w) w = D.B.idealNorm D.pullbackWeightIdeal w :=
    ballSup_eq_idealNorm_of_le C D.st_s.1 sW.1 hw hg ht00 (ht0le.trans hsW) ht01
  obtain ⟨hc, ha, -⟩ := D.spec w hw hg
  have hc' : D.B.idealNorm D.c w = D.B.idealNorm D.pullbackWeightIdeal w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) := by
    rw [hc, ← hg2]
    exact congrArg (· * _) hBs
  have ha' : D.B.idealNorm D.a w = D.B.idealNorm D.pullbackWeightIdeal w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) := by
    rw [ha, ← hg2]
    exact congrArg (fun x => x ^ D.M * _) hBs
  refine ⟨hg2, ht00, ht01, hBs, hc', ha', ?_⟩
  rw [hc', idealNorm_mulIdeal L D.B hw sW (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)),
    idealNorm_mulIdeal L D.B hw (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _), idealNorm_powIdeal L D.B hw D.st_s,
    idealNorm_powIdeal L D.B hw (D.isStable_commonValueAddUniformizer C), hg2]

end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
