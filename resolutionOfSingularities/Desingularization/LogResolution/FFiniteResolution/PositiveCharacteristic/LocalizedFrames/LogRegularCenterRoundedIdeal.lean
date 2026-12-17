import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundedIdealStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)

set_option maxHeartbeats 1600000 in
theorem exists_isLogRegular_center_roundedIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h4 : RoundTubeProperties k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1))
    (hgsB : IsLogRegularAtCenter D.B.F D.pullbackTargetIdeal u) {ys y' x3 : Subalgebra k D.B.K} (hys : IsCenterOnBlowup D.B.F D.s u ys) (gys : IsLogRegular D.B.boundaryIdeal ys)
    (hy' : IsCenterOnBlowup D.B.F D.s' u y') (dy'ys : Dominates y' ys) (hx3 : IsCenterOnBlowup D.B.F D.weightedLevelRefinedIdeal u x3) (gx3 : IsLogRegular D.B.boundaryIdeal x3)
    (hEq : D.B.IsEquivalentAt D.pullbackWeightIdeal D.weightedLevelRefinedIdeal u) {ga gb gc gs' : D.B.K} (hga : IsGeneratedByMonomials D.B.space D.B.F.π D.a x3 {ga})
    (hgb : IsGeneratedByMonomials D.B.space D.B.F.π D.b x3 {gb}) (hgc : IsGeneratedByMonomials D.B.space D.B.F.π D.c x3 {gc})
    (hgs' : IsGeneratedByMonomials D.B.space D.B.F.π D.s' x3 {gs'}) {u' : D.B'.Point} (hu'B : u' ∈ D.B'.F.tube D.B'.space)
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) (hr' : IsRestriction D.i' u' u) :
    ∃ zc, IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc ∧ IsLogRegular D.B'.boundaryIdeal zc ∧ D.B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.dominatingSpace D.twistedPullbackWeightIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have cf' := Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  have hXd' : ∀ R' ∈ D.B'.space, ∃ R ∈ D.B.space, Dominates R' (R.map D.i') := fun R' hR' => exists_dominates_map_of_isCube D.cube' hR'
  obtain ⟨zc, hzcC, hczc⟩ := hu'C.2.2
  have hzRI : IsCenterOnBlowup D.B'.F D.roundedIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).1 ⟨hzcC, hczc⟩
  have hzX := hzcC
  rw [D.round.X_eq] at hzX
  obtain ⟨-, ⟨y, hyV, hzy⟩, -⟩ := hzX
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  have hyy' : y = y' := isCenterOnModel_unique C qs' hu ⟨hyV.1, hasCenter_of_restriction_of_dominates_map hr' hczc hzy⟩ hy'
  subst hyy'
  obtain ⟨R0, hR0, hzR0⟩ := exists_dominates_of_mem_normalizedBlowup hzRI.1
  have locz := L.valuation_point.cen_loc hczc
  have sRI := D.isStable_roundedIdeal Fm C
  have qRI := sRI.1
  have sT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]; exact isStable_powIdeal C _ (cf'.2.2.2.2.2.1 ()).1 _
  have qp := fun {J : IdealSheaf k D.B.K} (h : D.B.IsStable J) => (D.isStable_pullbackIdeal Fm h).1
  have sabc := isStable_mulIdeal C _ D.st_a (isStable_mulIdeal C _ D.st_b D.st_c)
  have swall := isStable_addIdeal C _ (isStable_mulIdeal C _ sT (D.isStable_pullbackIdeal Fm D.st_b)) (D.isStable_pullbackIdeal Fm D.st_a)
  have prRI : IsPrincipalAt (pullback D.B'.space (mulIdeal (pullbackIdeal D.i' D.B.space D.s') (mulIdeal (pullbackIdeal D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
      (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullbackIdeal D.i' D.B.space D.b)) (pullbackIdeal D.i' D.B.space D.a))))) zc := isPrincipalAt_of_mem_normalizedBlowup L qRI hzRI.1
  obtain ⟨prps', prX2⟩ := (C.cn.pr_mul qRI (qp D.st_s') (isStable_mulIdeal C _ (D.isStable_pullbackIdeal Fm sabc) swall).1 hzRI.1).1 prRI
  obtain ⟨prpabc, -⟩ := (C.cn.pr_mul qRI (qp sabc) swall.1 hzRI.1).1 prX2
  obtain ⟨-, prpbc⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_a) (qp (isStable_mulIdeal C _ D.st_b D.st_c))).1 prpabc
  obtain ⟨-, prpc⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_b) (qp D.st_c)).1 prpbc
  have sH := D.isStable_weightedIdeal Fm C hW
  have hJu := (idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2
  have hgsu : IsLogRegularAtCenter D.B.F D.s u := ⟨ys, hys, gys⟩
  have hle : ∀ w' ∈ D.B'.F.tube {zc}, D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal) w' ≤ D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.c) w' := by
    intro w' hw'
    obtain ⟨hw'X, hcw'⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton hR0 hzR0 hw'
    obtain ⟨w, hwB, hrw, -, hJ', -⟩ := cf'.2.2.2.2.2.2.1 w' hw'X
    have hcw : w.HasCenterOn y := hasCenter_of_restriction_of_dominates_map hrw hcw' hzy
    have hwV : w ∈ D.B.F.tube D.dominatingSpace := ⟨hwB.1, hwB.2.1, y, hyV, hcw⟩
    have gs'w : IsLogRegularAtCenter D.B.F D.s' w := ⟨y, ⟨hyV.1, hcw⟩, D.rad.good y hyV⟩
    rw [hJ' D.twistedPullbackWeightIdeal sH.1.1, hJ' D.c D.st_c.1.1]
    have hnb := idealNorm_pos_of_isLogRegularAtCenter C D.B hwB D.st_s' D.st_b gs'w
    have hna0 := idealNorm_nonneg L D.B hwB D.st_a
    have hΛ0 : 0 ≤ (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
    have hΛeq : ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
      rw [Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
    have hn := D.rad.num w hwV _ hΛ0 hΛeq
    calc D.B.idealNorm D.twistedPullbackWeightIdeal w ≤ ballSup D.B.F D.s' D.twistedPullbackWeightIdeal ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) w :=
          idealNorm_le_ballSup C qs' sH.1 hwB gs'w hΛ0 hn.1
      _ = D.B.idealNorm D.c w := by rw [hn.2.2.2.2.1, pow_zero, mul_one]
  have heq : D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal) u' = D.B'.idealNorm (pullbackIdeal D.i' D.B.space D.c) u' := by
    rw [hJu D.twistedPullbackWeightIdeal sH.1.1, hJu D.c D.st_c.1.1]
    exact (D.idealNorm_formulas_of_coordinate_le L Fm C hW hu hgsu hlu).2.2.2.2.2.2
  have eHc := C.cn.pr_of_le qRI (qp sH) (qp D.st_c) hzRI.1 prpc hle (mem_tube_singleton_of_hasCenter hu'B hczc) heq
  have prpH : IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space D.twistedPullbackWeightIdeal)) zc := by
    unfold IsPrincipalAt; rw [eHc]; exact prpc
  obtain ⟨prpsW, -⟩ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW))
    (qp (isStable_mulIdeal C _ (isStable_powIdeal C _ D.st_s _) (isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)))).1 prpH
  have sπ := isStable_boundaryIdeal C D.B
  obtain ⟨yB, hyB⟩ := exists_isCenterOnModel C qsB hu
  obtain ⟨RyB, hRyB, hyBR⟩ := exists_dominates_of_mem_normalizedBlowup hyB.1
  have prlamy : IsPrincipalAt (pullback D.B.space (principalIdeal D.lam)) yB :=
    ⟨D.lam, (principalIdeal_isGeneratedByMonomials L D.B hRyB (L.valuation_point.cen_loc hyB.2) hyBR (D.lam_mono RyB hRyB)).2⟩
  have seeLam : D.B.IsDominatedAt D.pullbackTargetIdeal (principalIdeal D.lam) u := C.cn.pr_see D.B.pp qsB D.lam_st.1 hu hgsB ⟨yB, hyB, prlamy⟩
  have opsπ := C.see.ops D.B D.pullbackTargetIdeal D.B.F.π D.B.F.π qsB sπ.1 sπ.1 u hu
  have seePow : D.B.IsDominatedAt D.pullbackTargetIdeal (powIdeal D.B.F.π (D.M₀ + 1)) u :=
    (opsπ.2.2.1 (D.M₀ + 1) (Nat.succ_pos _)).2 (opsπ.2.2.2.2.2 hgsB).2
  have seeLev : D.B.IsDominatedAt D.pullbackTargetIdeal D.levelIdeal u :=
    (C.see.ops D.B D.pullbackTargetIdeal _ (principalIdeal D.lam) qsB (isStable_powIdeal C _ sπ _).1 D.lam_st.1 u hu).2.1 seePow seeLam
  obtain ⟨Rl, hRl, prRl⟩ := D.pr₁ u hu seeLev
  rw [isCenterOnModel_unique C qs hu hRl hys] at prRl
  obtain ⟨gl, hgl⟩ := C.cn.pr_up qs qs' hys.1 hy'.1 dy'ys prRl
  obtain ⟨Ry', hRy', hy'R⟩ := exists_dominates_of_mem_normalizedBlowup hy'.1
  obtain ⟨R1, hR1, hd1⟩ := hXd' R0 hR0
  have prplev : IsPrincipalAt (pullback D.B'.space (pullbackIdeal D.i' D.B.space D.levelIdeal)) zc :=
    ⟨_, pullback_pullbackIdeal_eq_spanIn_singleton L D.i' D.B.F.var D.B'.F.var hRy' (L.valuation_point.cen_loc hy'.2) hy'R hgl hR1 hR0 hd1 locz hzR0 hzy⟩
  have prpQ := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW)) (qp (D.isStable_levelIdeal C))).2 ⟨prpsW, prplev⟩
  have prpQs := (isPrincipalAt_pullbackIdeal_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_wallLevelIdeal Fm C hW)) (qp D.st_s')).2 ⟨prpQ, prps'⟩
  have qpQs := qp (D.isStable_wallLevelCenterIdeal Fm C hW)
  obtain ⟨y'', hy''⟩ := exists_isCenterOnModel C qpQs hu'B
  have domzy : Dominates zc y'' := (C.cn.dom qpQs qRI hu'B hy'' hzRI).2 prpQs
  have gdQs : IsLogRegularAtCenter D.B.F D.weightedLevelRefinedIdeal u := ⟨x3, hx3, gx3⟩
  have cgQs := Fm.cubeGood D.B D.B' D.i' Unit _ _ D.cube' D.weightedLevelRefinedIdeal qQs u' hu'B u hr' gdQs
  have goody'' := isLogRegular_of_isCenterOnModel C qpQs hu'B cgQs.1 hy''
  have dy''x3 := dominates_map_of_isCube Fm D.cube' hu'B hr' qQs hx3 hy''
  obtain ⟨R'', hR'', hy''R''⟩ := exists_dominates_of_mem_normalizedBlowup hy''.1
  have locy'' := L.valuation_point.cen_loc hy''.2
  obtain ⟨R3, hMemSpace, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Dominates x3 R := ⟨R3, hMemSpace, hx3R3⟩
  have b'' : ∃ R ∈ D.B'.space, Dominates y'' R := ⟨R'', hR'', hy''R''⟩
  have tr := fun {J : IdealSheaf k D.B.K} {g : D.B.K} (h : IsGeneratedByMonomials D.B.space D.B.F.π J x3 {g}) =>
    isGeneratedByMonomials_pullbackIdeal L D.i' D.B.pp hXd' D.cube'.π_eq hMemSpace loc3 hx3R3 h hR'' locy'' hy''R'' dy''x3
  have habc := isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 hga (isGeneratedByMonomials_mulIdeal L D.B.F.var loc3 b3 hgb hgc)
  simp only [Set.singleton_mul_singleton] at habc
  have hTM := principalIdeal_isGeneratedByMonomials L D.B' hR'' locy'' hy''R''
    (pow_mem_monomials ((cf'.2.2.2.2.2.1 ()).2 R'' hR'') D.M D.M_pos)
  have hRIMS := isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' (tr hgs') (isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' (tr habc)
    (isGeneratedByMonomials_addIdeal L D.B'.F.var locy'' b'' (isGeneratedByMonomials_mulIdeal L D.B'.F.var locy'' b'' hTM (tr hgb)) (tr hga)))
  have lbz := isLogBlowupPoint_of_isGeneratedByMonomials C qpQs qRI hu'B hy'' hzRI domzy hRIMS
  have gz := C.lb.good D.B'.pp qpQs qRI hu'B hy'' hzRI goody'' lbz
  have gdsW : IsLogRegularAtCenter D.B.F D.pullbackWeightIdeal u := (C.see.ops D.B D.pullbackWeightIdeal D.weightedLevelRefinedIdeal D.weightedLevelRefinedIdeal qsW qQs qQs u hu).2.2.2.2.1 hEq.1
  have upW := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.pullbackWeightIdeal D.weightedLevelRefinedIdeal qsW qQs u' hu'B u hr' gdsW
  have upQ := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.weightedLevelRefinedIdeal D.pullbackWeightIdeal qQs qsW u' hu'B u hr' gdQs
  have sWW := D.isStable_pullbackIdeal Fm (D.isStable_pullbackOfW Fm hW)
  have sQs' := D.isStable_pullbackIdeal Fm (D.isStable_wallLevelCenterIdeal Fm C hW)
  refine ⟨zc, hzRI, gz.1, ?_, ?_⟩
  · exact C.see.trans D.B' D.roundedIdeal _ D.roundingPullbackWeightIdeal sRI sQs' sWW u' hu'B gz.2.1.2 (upQ.2 hEq.2)
  · exact C.see.trans D.B' D.roundingPullbackWeightIdeal _ D.roundedIdeal sWW sQs' sRI u' hu'B (upW.2 hEq.1) gz.2.1.1
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
