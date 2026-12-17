import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.StableIdealPullback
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

set_option maxHeartbeats 1600000 in
theorem exists_roundingIdeal_center_hasLogCoordinates (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.variety) (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1))
    (hgsB : HasLogCoordinatesAtCenter D.B.F D.pulledCenterIdeal u) {ys y' x3 : Subalgebra vk.integer D.B.K} (hys : IsCenterOnModel D.B.F D.s u ys) (gys : HasLogCoordinates D.B.boundaryIdeal ys)
    (hy' : IsCenterOnModel D.B.F D.s' u y') (dy'ys : Dominates y' ys) (hx3 : IsCenterOnModel D.B.F D.wallLevelIdealMulRefined u x3) (gx3 : HasLogCoordinates D.B.boundaryIdeal x3)
    (hEq : D.B.EquivalentAt D.pulledWallIdeal D.wallLevelIdealMulRefined u) {ga gb gc gs' : D.B.K} (hga : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.a x3 {ga})
    (hgb : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.b x3 {gb}) (hgc : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.c x3 {gc})
    (hgs' : IsGeneratedByMonomialsAt D.B.variety D.B.F.π D.s' x3 {gs'}) {u' : D.B'.Point} (hu'B : u' ∈ D.B'.F.tube D.B'.variety)
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) (hr' : IsRestriction D.i' u' u) :
    ∃ zc, IsCenterOnModel D.B'.F D.roundingIdeal u' zc ∧ HasLogCoordinates D.B'.boundaryIdeal zc ∧ D.B'.EquivalentAt D.roundingIdeal D.roundedWallIdeal u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingModels D.twistedWallIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have cf' := Fm.cube_properties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  have hXd' : ∀ R' ∈ D.B'.variety, ∃ R ∈ D.B.variety, Dominates R' (R.map D.i') := fun R' hR' => exists_dominates_map_of_isCube D.cube' hR'
  obtain ⟨zc, hzcC, hczc⟩ := hu'C.2.2
  have hzRI : IsCenterOnModel D.B'.F D.roundingIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).1 ⟨hzcC, hczc⟩
  have hzX := hzcC
  rw [D.round.X_eq] at hzX
  obtain ⟨-, ⟨y, hyV, hzy⟩, -⟩ := hzX
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qsB := (D.isStableIdeal_pulledCenterIdeal Fm ht).1
  have qsW := (D.isStableIdeal_pulledWallIdeal Fm hW).1
  have qQs := (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW).1
  have hyy' : y = y' := isCenterOnModel_unique C qs' hu ⟨hyV.1, hasCenter_of_restriction hr' hczc hzy⟩ hy'
  subst hyy'
  obtain ⟨R0, hR0, hzR0⟩ := exists_dominates_of_mem_normalizedBlowup hzRI.1
  have locz := L.valuation_point.cen_loc hczc
  have sRI := D.isStableIdeal_definingIdeal Fm C
  have qRI := sRI.1
  have sT : D.B'.IsStableIdeal (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]; exact isStableIdeal_idealPow C _ (cf'.2.2.2.2.2.1 ()).1 _
  have qp := fun {J : IdealSheaf vk D.B.K} (h : D.B.IsStableIdeal J) => (D.isStableIdeal_pullbackIdeal Fm h).1
  have sabc := isStableIdeal_idealMul C _ D.st_a (isStableIdeal_idealMul C _ D.st_b D.st_c)
  have swall := isStableIdeal_idealAdd C _ (isStableIdeal_idealMul C _ sT (D.isStableIdeal_pullbackIdeal Fm D.st_b)) (D.isStableIdeal_pullbackIdeal Fm D.st_a)
  have prRI : IsPrincipalAt (pullback D.B'.variety (idealMul (pullbackIdeal D.i' D.B.variety D.s') (idealMul (pullbackIdeal D.i' D.B.variety (idealMul D.a (idealMul D.b D.c)))
      (idealAdd (idealMul (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.variety D.b)) (pullbackIdeal D.i' D.B.variety D.a))))) zc := isPrincipalAt_pullback_of_mem_normalizedBlowup L qRI hzRI.1
  obtain ⟨prps', prX2⟩ := (C.cn.pr_mul qRI (qp D.st_s') (isStableIdeal_idealMul C _ (D.isStableIdeal_pullbackIdeal Fm sabc) swall).1 hzRI.1).1 prRI
  obtain ⟨prpabc, -⟩ := (C.cn.pr_mul qRI (qp sabc) swall.1 hzRI.1).1 prX2
  obtain ⟨-, prpbc⟩ := (isPrincipalAt_pullbackIdeal_idealMul_iff L C hXd' qRI hzRI.1 locz (qp D.st_a) (qp (isStableIdeal_idealMul C _ D.st_b D.st_c))).1 prpabc
  obtain ⟨-, prpc⟩ := (isPrincipalAt_pullbackIdeal_idealMul_iff L C hXd' qRI hzRI.1 locz (qp D.st_b) (qp D.st_c)).1 prpbc
  have sH := D.isStableIdeal_twistedWallIdeal Fm C hW
  have hJu := (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2
  have hgsu : HasLogCoordinatesAtCenter D.B.F D.s u := ⟨ys, hys, gys⟩
  have hle : ∀ w' ∈ D.B'.F.tube {zc}, D.B'.idealNorm (pullbackIdeal D.i' D.B.variety D.twistedWallIdeal) w' ≤ D.B'.idealNorm (pullbackIdeal D.i' D.B.variety D.c) w' := by
    intro w' hw'
    obtain ⟨hw'X, hcw'⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton hR0 hzR0 hw'
    obtain ⟨w, hwB, hrw, -, hJ', -⟩ := cf'.2.2.2.2.2.2.1 w' hw'X
    have hcw : w.HasCenter y := hasCenter_of_restriction hrw hcw' hzy
    have hwV : w ∈ D.B.F.tube D.dominatingModels := ⟨hwB.1, hwB.2.1, y, hyV, hcw⟩
    have gs'w : HasLogCoordinatesAtCenter D.B.F D.s' w := ⟨y, ⟨hyV.1, hcw⟩, D.rad.good y hyV⟩
    rw [hJ' D.twistedWallIdeal sH.1.1, hJ' D.c D.st_c.1.1]
    have hnb := idealNorm_pos C D.B hwB D.st_s' D.st_b gs'w
    have hna0 := idealNorm_nonneg L D.B hwB D.st_a
    have hΛ0 : 0 ≤ (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
    have hΛeq : ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
      rw [Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
    have hn := D.rad.num w hwV _ hΛ0 hΛeq
    calc D.B.idealNorm D.twistedWallIdeal w ≤ supNormOnBall D.B.F D.s' D.twistedWallIdeal ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) w :=
          idealNorm_le_supNormOnBall C qs' sH.1 hwB gs'w hΛ0 hn.1
      _ = D.B.idealNorm D.c w := by rw [hn.2.2.2.2.1, pow_zero, mul_one]
  have heq : D.B'.idealNorm (pullbackIdeal D.i' D.B.variety D.twistedWallIdeal) u' = D.B'.idealNorm (pullbackIdeal D.i' D.B.variety D.c) u' := by
    rw [hJu D.twistedWallIdeal sH.1.1, hJu D.c D.st_c.1.1]
    exact (D.idealNorm_eq_of_commonCoordinate_small L Fm C hW hu hgsu hlu).2.2.2.2.2.2
  have eHc := C.cn.pr_of_le qRI (qp sH) (qp D.st_c) hzRI.1 prpc hle (mem_tube_singleton_of_hasCenter hu'B hczc) heq
  have prpH : IsPrincipalAt (pullback D.B'.variety (pullbackIdeal D.i' D.B.variety D.twistedWallIdeal)) zc := by
    unfold IsPrincipalAt; rw [eHc]; exact prpc
  obtain ⟨prpsW, -⟩ := (isPrincipalAt_pullbackIdeal_idealMul_iff L C hXd' qRI hzRI.1 locz (qp (D.isStableIdeal_pulledWallIdeal Fm hW))
    (qp (isStableIdeal_idealMul C _ (isStableIdeal_idealPow C _ D.st_s _) (isStableIdeal_idealPow C _ (D.isStableIdeal_shiftedIdeal C) _)))).1 prpH
  have sπ := isStableIdeal_boundaryIdeal C D.B
  obtain ⟨yB, hyB⟩ := exists_isCenterOnModel C qsB hu
  obtain ⟨RyB, hRyB, hyBR⟩ := exists_dominates_of_mem_normalizedBlowup hyB.1
  have prlamy : IsPrincipalAt (pullback D.B.variety (principalIdeal D.lam)) yB :=
    ⟨D.lam, (principalIdeal_isGeneratedByMonomialsAt L D.B hRyB (L.valuation_point.cen_loc hyB.2) hyBR (D.lam_mono RyB hRyB)).2⟩
  have seeLam : D.B.BoundsIdealAt D.pulledCenterIdeal (principalIdeal D.lam) u := C.cn.pr_see D.B.pp qsB D.lam_st.1 hu hgsB ⟨yB, hyB, prlamy⟩
  have opsπ := C.see.ops D.B D.pulledCenterIdeal D.B.F.π D.B.F.π qsB sπ.1 sπ.1 u hu
  have seePow : D.B.BoundsIdealAt D.pulledCenterIdeal (idealPow D.B.F.π (D.M₀ + 1)) u :=
    (opsπ.2.2.1 (D.M₀ + 1) (Nat.succ_pos _)).2 (opsπ.2.2.2.2.2 hgsB).2
  have seeLev : D.B.BoundsIdealAt D.pulledCenterIdeal D.levelIdeal u :=
    (C.see.ops D.B D.pulledCenterIdeal _ (principalIdeal D.lam) qsB (isStableIdeal_idealPow C _ sπ _).1 D.lam_st.1 u hu).2.1 seePow seeLam
  obtain ⟨Rl, hRl, prRl⟩ := D.pr₁ u hu seeLev
  rw [isCenterOnModel_unique C qs hu hRl hys] at prRl
  obtain ⟨gl, hgl⟩ := C.cn.pr_up qs qs' hys.1 hy'.1 dy'ys prRl
  obtain ⟨Ry', hRy', hy'R⟩ := exists_dominates_of_mem_normalizedBlowup hy'.1
  obtain ⟨R1, hR1, hd1⟩ := hXd' R0 hR0
  have prplev : IsPrincipalAt (pullback D.B'.variety (pullbackIdeal D.i' D.B.variety D.levelIdeal)) zc :=
    ⟨_, pullback_pullbackIdeal_eq_span_singleton L D.i' D.B.F.var D.B'.F.var hRy' (L.valuation_point.cen_loc hy'.2) hy'R hgl hR1 hR0 hd1 locz hzR0 hzy⟩
  have prpQ := (isPrincipalAt_pullbackIdeal_idealMul_iff L C hXd' qRI hzRI.1 locz (qp (D.isStableIdeal_pulledWallIdeal Fm hW)) (qp (D.isStableIdeal_levelIdeal C))).2 ⟨prpsW, prplev⟩
  have prpQs := (isPrincipalAt_pullbackIdeal_idealMul_iff L C hXd' qRI hzRI.1 locz (qp (D.isStableIdeal_wallLevelIdeal Fm C hW)) (qp D.st_s')).2 ⟨prpQ, prps'⟩
  have qpQs := qp (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW)
  obtain ⟨y'', hy''⟩ := exists_isCenterOnModel C qpQs hu'B
  have domzy : Dominates zc y'' := (C.cn.dom qpQs qRI hu'B hy'' hzRI).2 prpQs
  have gdQs : HasLogCoordinatesAtCenter D.B.F D.wallLevelIdealMulRefined u := ⟨x3, hx3, gx3⟩
  have cgQs := Fm.cubeGood D.B D.B' D.i' Unit _ _ D.cube' D.wallLevelIdealMulRefined qQs u' hu'B u hr' gdQs
  have goody'' := hasLogCoordinates_of_isCenterOnModel C qpQs hu'B cgQs.1 hy''
  have dy''x3 := dominates_map_of_isCube Fm D.cube' hu'B hr' qQs hx3 hy''
  obtain ⟨R'', hR'', hy''R''⟩ := exists_dominates_of_mem_normalizedBlowup hy''.1
  have locy'' := L.valuation_point.cen_loc hy''.2
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.variety, Dominates x3 R := ⟨R3, hMemBlowup, hx3R3⟩
  have b'' : ∃ R ∈ D.B'.variety, Dominates y'' R := ⟨R'', hR'', hy''R''⟩
  have tr := fun {J : IdealSheaf vk D.B.K} {g : D.B.K} (h : IsGeneratedByMonomialsAt D.B.variety D.B.F.π J x3 {g}) =>
    isGeneratedByMonomialsAt_pullbackIdeal L D.i' D.B.pp hXd' D.cube'.π_eq hMemBlowup loc3 hx3R3 h hR'' locy'' hy''R'' dy''x3
  have habc := isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 hga (isGeneratedByMonomialsAt_idealMul L D.B.F.var loc3 b3 hgb hgc)
  simp only [Set.singleton_mul_singleton] at habc
  have hTM := principalIdeal_isGeneratedByMonomialsAt L D.B' hR'' locy'' hy''R''
    (pow_mem_monomials ((cf'.2.2.2.2.2.1 ()).2 R'' hR'') D.M D.M_pos)
  have hRIMS := isGeneratedByMonomialsAt_idealMul L D.B'.F.var locy'' b'' (tr hgs') (isGeneratedByMonomialsAt_idealMul L D.B'.F.var locy'' b'' (tr habc)
    (isGeneratedByMonomialsAt_idealAdd L D.B'.F.var locy'' b'' (isGeneratedByMonomialsAt_idealMul L D.B'.F.var locy'' b'' hTM (tr hgb)) (tr hga)))
  have lbz := isPointOfLogBlowup_of_isGeneratedByMonomialsAt C qpQs qRI hu'B hy'' hzRI domzy hRIMS
  have gz := C.lb.good D.B'.pp qpQs qRI hu'B hy'' hzRI goody'' lbz
  have gdsW : HasLogCoordinatesAtCenter D.B.F D.pulledWallIdeal u := (C.see.ops D.B D.pulledWallIdeal D.wallLevelIdealMulRefined D.wallLevelIdealMulRefined qsW qQs qQs u hu).2.2.2.2.1 hEq.1
  have upW := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.pulledWallIdeal D.wallLevelIdealMulRefined qsW qQs u' hu'B u hr' gdsW
  have upQ := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.wallLevelIdealMulRefined D.pulledWallIdeal qQs qsW u' hu'B u hr' gdQs
  have sWW := D.isStableIdeal_pullbackIdeal Fm (D.isStableIdeal_pulledWallIdeal Fm hW)
  have sQs' := D.isStableIdeal_pullbackIdeal Fm (D.isStableIdeal_wallLevelIdealMulRefined Fm C hW)
  refine ⟨zc, hzRI, gz.1, ?_, ?_⟩
  · exact C.see.trans D.B' D.roundingIdeal _ D.roundedWallIdeal sRI sQs' sWW u' hu'B gz.2.1.2 (upQ.2 hEq.2)
  · exact C.see.trans D.B' D.roundedWallIdeal _ D.roundingIdeal sWW sQs' sRI u' hu'B (upW.2 hEq.1) gz.2.1.1
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
