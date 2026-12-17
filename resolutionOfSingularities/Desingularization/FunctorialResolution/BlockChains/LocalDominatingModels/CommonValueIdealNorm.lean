import Desingularization.SemistableReduction.LocalDominatingModels.CommonValueIdealNorm
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LogRegularModelCenterChain
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space)
include L hw
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal {I J : Desingularization.LogRegularModels.IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) : B.idealNorm (mulIdeal I J) w = B.idealNorm I w * B.idealNorm J w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_addIdeal {I J : Desingularization.LogRegularModels.IdealSheaf k B.K} (hI : B.IsStable I) (hJ : B.IsStable J) : B.idealNorm (addIdeal I J) w = max (B.idealNorm I w) (B.idealNorm J w) :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hJ.1.1 hw.2.2).2.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal {I : Desingularization.LogRegularModels.IdealSheaf k B.K} (hI : B.IsStable I) (n : ℕ) : B.idealNorm (powIdeal I n) w = B.idealNorm I w ^ n :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.1 n
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_nonneg {I : Desingularization.LogRegularModels.IdealSheaf k B.K} (hI : B.IsStable I) : 0 ≤ B.idealNorm I w :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.1
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_le_one {I : Desingularization.LogRegularModels.IdealSheaf k B.K} (hI : B.IsStable I) : B.idealNorm I w ≤ 1 :=
  (L.valuation_point.norm_ops B.F.var hI.1.1 hI.1.1 hw.2.2).2.2.2.2.2.1
end

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_pos_of_isGoodAtCenter (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {w : B.Point} (hw : w ∈ B.F.tube B.space) {s J : Desingularization.LogRegularModels.IdealSheaf k B.K} (hs : B.IsStable s)
    (hJ : B.IsStable J) (hg : IsLogRegularAtCenterOnBlowup B.F s w) : 0 < B.idealNorm J w :=
  ((C.num _ _ B.F s J hs.1 hJ.1 w hw).2 hg).2.1

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.idealNorm_eq_of_commonValue_le (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (hW : A.IsStable W) {w : D.B.Point} (hw : w ∈ D.B.F.tube D.B.space)
    (hg : IsLogRegularAtCenterOnBlowup D.B.F D.s w) (hl : D.B.idealNorm (principalIdeal D.lam) w ≤ D.B.idealNorm D.B.F.π w ^ (D.M₀ + 1)) :
    D.B.idealNorm D.commonValueAddUniformizer w = D.B.idealNorm D.B.F.π w ∧ 0 ≤ D.normRatio w ∧ D.normRatio w ≤ 1 ∧ ballSup D.B.F D.s D.pullbackOfW (D.normRatio w) w = D.B.idealNorm D.pullbackOfW w ∧
    D.B.idealNorm D.c w = D.B.idealNorm D.pullbackOfW w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) ∧
    D.B.idealNorm D.a w = D.B.idealNorm D.pullbackOfW w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) ∧
    D.B.idealNorm D.weightedIdeal w = D.B.idealNorm D.c w := by
  have sπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal C D.B
  have sW := D.isStable_pullbackOfW Fm hW
  have hπpos : 0 < D.B.idealNorm D.B.F.π w := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_pos_of_isGoodAtCenter C D.B hw D.st_s sπ hg
  have hπ1 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_le_one L D.B hw sπ
  have hl0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_nonneg L D.B hw D.lam_st
  have hg2 : D.B.idealNorm D.commonValueAddUniformizer w = D.B.idealNorm D.B.F.π w := by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_addIdeal L D.B hw D.lam_st sπ]
    exact max_eq_right (hl.trans (pow_le_of_le_one hπpos.le hπ1 (Nat.succ_ne_zero _)))
  obtain ⟨wA, hwA, -, hπeq, hJeq, -⟩ := (Fm.cubeProperties A D.B D.i D.ι D.v _ D.cube).2.2.2.2.2.2.1 w hw
  have hsW : D.B.idealNorm D.B.F.π w ^ D.M₀ ≤ D.B.idealNorm D.pullbackOfW w := by
    rw [hπeq, hJeq W hW.1.1]; exact D.hM₀ wA hwA
  have ht0 : D.normRatio w = D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.B.F.π w := by
    show D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.commonValueAddUniformizer w = _
    rw [hg2]
  have ht0le : D.normRatio w ≤ D.B.idealNorm D.B.F.π w ^ D.M₀ := by
    rw [ht0, div_le_iff₀ hπpos, ← pow_succ]; exact hl
  have ht00 : 0 ≤ D.normRatio w := by rw [ht0]; exact div_nonneg hl0 hπpos.le
  have ht01 : D.normRatio w ≤ 1 := ht0le.trans (pow_le_one₀ hπpos.le hπ1)
  have hBs : ballSup D.B.F D.s D.pullbackOfW (D.normRatio w) w = D.B.idealNorm D.pullbackOfW w :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.ballSup_eq_idealNorm_of_le_idealNorm C D.st_s.1 sW.1 hw hg ht00 (ht0le.trans hsW) ht01
  obtain ⟨hc, ha, -⟩ := D.spec w hw hg
  have hc' : D.B.idealNorm D.c w = D.B.idealNorm D.pullbackOfW w * (D.B.idealNorm D.s w ^ D.d₁ * D.B.idealNorm D.B.F.π w ^ D.d₂) := by
    rw [hc, ← hg2]; exact congrArg (· * _) hBs
  have ha' : D.B.idealNorm D.a w = D.B.idealNorm D.pullbackOfW w ^ D.M * (D.B.idealNorm D.s w ^ D.d₃ * D.B.idealNorm D.B.F.π w ^ D.d₄) := by
    rw [ha, ← hg2]; exact congrArg (fun x => x ^ D.M * _) hBs
  refine ⟨hg2, ht00, ht01, hBs, hc', ha', ?_⟩
  rw [hc', _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw sW (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)),
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_mulIdeal L D.B hw (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _), _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw D.st_s,
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_powIdeal L D.B hw (D.isStable_commonValueAddUniformizer C), hg2]
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
