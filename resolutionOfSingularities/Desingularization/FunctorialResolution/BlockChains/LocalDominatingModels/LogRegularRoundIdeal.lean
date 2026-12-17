import Desingularization.SemistableReduction.LocalDominatingModels.LogRegularRoundIdeal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundIdealPullAlong
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.exists_isLogRegular_isModelCenter_roundIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k) (ht : A.IsStable t) (hW : A.IsStable W) {u : D.B.Point}
    (hu : u ∈ D.B.F.tube D.B.space) (hlu : D.B.idealNorm (principalIdeal D.lam) u ≤ D.B.idealNorm D.B.F.π u ^ (D.M₀ + 1))
    (hgsB : IsLogRegularAtCenterOnBlowup D.B.F D.pullbackOfT u) {ys y' x3 : Subalgebra k D.B.K} (hys : IsCenterOnNormalizedBlowup D.B.F D.s u ys) (gys : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal ys)
    (hy' : IsCenterOnNormalizedBlowup D.B.F D.s' u y') (dy'ys : Desingularization.LogRegularModels.Dominates y' ys) (hx3 : IsCenterOnNormalizedBlowup D.B.F D.wallLevelCenterIdeal u x3) (gx3 : Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal x3)
    (hEq : D.B.BoundsMutually D.pullbackOfW D.wallLevelCenterIdeal u) {ga gb gc gs' : D.B.K} (hga : IsMonomialGenerators D.B.space D.B.F.π D.a x3 {ga})
    (hgb : IsMonomialGenerators D.B.space D.B.F.π D.b x3 {gb}) (hgc : IsMonomialGenerators D.B.space D.B.F.π D.c x3 {gc})
    (hgs' : IsMonomialGenerators D.B.space D.B.F.π D.s' x3 {gs'}) {u' : D.B'.Point} (hu'B : u' ∈ D.B'.F.tube D.B'.space)
    (hu'C : u' ∈ D.Cf.tube D.Cf.X) (hr' : IsRestriction D.i' u' u) :
    ∃ zc, IsCenterOnNormalizedBlowup D.B'.F D.roundIdeal u' zc ∧ Desingularization.LogRegularModels.IsLogRegular D.B'.uniformizerIdeal zc ∧ D.B'.BoundsMutually D.roundIdeal D.roundPullbackOfW u' := by
  have rt := h4 D.B D.B' D.i' D.T D.N' D.s' D.centerSpace D.weightedIdeal D.a D.b D.c D.M 0 D.Cf D.c₀ D.c₁ D.round
  have cf' := Fm.cubeProperties D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube'
  have hXd' : ∀ R' ∈ D.B'.space, ∃ R ∈ D.B.space, Desingularization.LogRegularModels.Dominates R' (R.map D.i') := fun R' hR' => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_dominates_map_of_isCube D.cube' hR'
  obtain ⟨zc, hzcC, hczc⟩ := hu'C.2.2
  have hzRI : IsCenterOnNormalizedBlowup D.B'.F D.roundIdeal u' zc := ((rt.2.2.2.2.2.2 u' hu'C zc).1).1 ⟨hzcC, hczc⟩
  have hzX := hzcC
  rw [D.round.X_eq] at hzX
  obtain ⟨-, ⟨y, hyV, hzy⟩, -⟩ := hzX
  have qs := D.st_s.1
  have qs' := D.st_s'.1
  have qsB := (D.isStable_pullbackOfT Fm ht).1
  have qsW := (D.isStable_pullbackOfW Fm hW).1
  have qQs := (D.isStable_wallLevelCenterIdeal Fm C hW).1
  have hyy' : y = y' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isModelCenter_unique C qs' hu ⟨hyV.1, hasCenter_of_comap_of_dominates hr' hczc hzy⟩ hy'
  subst hyy'
  obtain ⟨R0, hR0, hzR0⟩ := exists_dominates_of_mem_normalizedBlowup hzRI.1
  have locz := L.valuation_point.cen_loc hczc
  have sRI := D.isStable_roundIdeal Fm C
  have qRI := sRI.1
  have sT : D.B'.IsStable (principalIdeal (D.T ^ D.M)) := by
    rw [principalIdeal_pow]; exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (cf'.2.2.2.2.2.1 ()).1 _
  have qp := fun {J : Desingularization.LogRegularModels.IdealSheaf k D.B.K} (h : D.B.IsStable J) => (D.isStable_pullAlong Fm h).1
  have sabc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ D.st_a (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ D.st_b D.st_c)
  have swall := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_addIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ sT (D.isStable_pullAlong Fm D.st_b)) (D.isStable_pullAlong Fm D.st_a)
  have prRI : IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B'.space (mulIdeal (pullAlong D.i' D.B.space D.s') (mulIdeal (pullAlong D.i' D.B.space (mulIdeal D.a (mulIdeal D.b D.c)))
      (addIdeal (mulIdeal (principalIdeal (D.T ^ D.M)) (pullAlong D.i' D.B.space D.b)) (pullAlong D.i' D.B.space D.a))))) zc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup L qRI hzRI.1
  obtain ⟨prps', prX2⟩ := (C.cn.pr_mul qRI (qp D.st_s') (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (D.isStable_pullAlong Fm sabc) swall).1 hzRI.1).1 prRI
  obtain ⟨prpabc, -⟩ := (C.cn.pr_mul qRI (qp sabc) swall.1 hzRI.1).1 prX2
  obtain ⟨-, prpbc⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_pullback_pullAlong_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_a) (qp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ D.st_b D.st_c))).1 prpabc
  obtain ⟨-, prpc⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_pullback_pullAlong_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp D.st_b) (qp D.st_c)).1 prpbc
  have sH := D.isStable_weightedIdeal Fm C hW
  have hJu := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_eq_of_isCube Fm D.cube' hu'B hr').2
  have hgsu : IsLogRegularAtCenterOnBlowup D.B.F D.s u := ⟨ys, hys, gys⟩
  have hle : ∀ w' ∈ D.B'.F.tube {zc}, D.B'.idealNorm (pullAlong D.i' D.B.space D.weightedIdeal) w' ≤ D.B'.idealNorm (pullAlong D.i' D.B.space D.c) w' := by
    intro w' hw'
    obtain ⟨hw'X, hcw'⟩ := mem_tube_and_hasCenter_of_mem_tube_singleton hR0 hzR0 hw'
    obtain ⟨w, hwB, hrw, -, hJ', -⟩ := cf'.2.2.2.2.2.2.1 w' hw'X
    have hcw : w.HasCenter y := hasCenter_of_comap_of_dominates hrw hcw' hzy
    have hwV : w ∈ D.B.F.tube D.centerSpace := ⟨hwB.1, hwB.2.1, y, hyV, hcw⟩
    have gs'w : IsLogRegularAtCenterOnBlowup D.B.F D.s' w := ⟨y, ⟨hyV.1, hcw⟩, D.rad.good y hyV⟩
    rw [hJ' D.weightedIdeal sH.1.1, hJ' D.c D.st_c.1.1]
    have hnb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_pos_of_isGoodAtCenter C D.B hwB D.st_s' D.st_b gs'w
    have hna0 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_nonneg L D.B hwB D.st_a
    have hΛ0 : 0 ≤ (D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹) := Real.rpow_nonneg (div_nonneg hna0 hnb.le) _
    have hΛeq : ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) ^ D.M * D.B.idealNorm D.b w = D.B.idealNorm D.a w := by
      rw [Real.rpow_inv_natCast_pow (div_nonneg hna0 hnb.le) D.M_pos.ne', div_mul_cancel₀ _ hnb.ne']
    have hn := D.rad.num w hwV _ hΛ0 hΛeq
    calc D.B.idealNorm D.weightedIdeal w ≤ ballSup D.B.F D.s' D.weightedIdeal ((D.B.idealNorm D.a w / D.B.idealNorm D.b w) ^ ((D.M : ℝ)⁻¹)) w :=
          _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.idealNorm_le_ballSup C qs' sH.1 hwB gs'w hΛ0 hn.1
      _ = D.B.idealNorm D.c w := by rw [hn.2.2.2.2.1, pow_zero, mul_one]
  have heq : D.B'.idealNorm (pullAlong D.i' D.B.space D.weightedIdeal) u' = D.B'.idealNorm (pullAlong D.i' D.B.space D.c) u' := by
    rw [hJu D.weightedIdeal sH.1.1, hJu D.c D.st_c.1.1]
    exact (D.idealNorm_eq_of_commonValue_le L Fm C hW hu hgsu hlu).2.2.2.2.2.2
  have eHc := C.cn.pr_of_le qRI (qp sH) (qp D.st_c) hzRI.1 prpc hle (mem_tube_singleton_of_hasCenter hu'B hczc) heq
  have prpH : IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space D.weightedIdeal)) zc := by
    unfold IsPrincipalAt; rw [eHc]; exact prpc
  obtain ⟨prpsW, -⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_pullback_pullAlong_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW))
    (qp (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_mulIdeal C _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ D.st_s _) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ (D.isStable_commonValueAddUniformizer C) _)))).1 prpH
  have sπ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_boundaryIdeal C D.B
  obtain ⟨yB, hyB⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qsB hu
  obtain ⟨RyB, hRyB, hyBR⟩ := exists_dominates_of_mem_normalizedBlowup hyB.1
  have prlamy : IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B.space (principalIdeal D.lam)) yB :=
    ⟨D.lam, (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_principalIdeal_of_mem_monomials L D.B hRyB (L.valuation_point.cen_loc hyB.2) hyBR (D.lam_mono RyB hRyB)).2⟩
  have seeLam : D.B.ModelBoundsTaylorNorm D.pullbackOfT (principalIdeal D.lam) u := C.cn.pr_see D.B.pp qsB D.lam_st.1 hu hgsB ⟨yB, hyB, prlamy⟩
  have opsπ := C.see.ops D.B D.pullbackOfT D.B.F.π D.B.F.π qsB sπ.1 sπ.1 u hu
  have seePow : D.B.ModelBoundsTaylorNorm D.pullbackOfT (powIdeal D.B.F.π (D.M₀ + 1)) u :=
    (opsπ.2.2.1 (D.M₀ + 1) (Nat.succ_pos _)).2 (opsπ.2.2.2.2.2 hgsB).2
  have seeLev : D.B.ModelBoundsTaylorNorm D.pullbackOfT D.uniformizerPowAddCommonValue u :=
    (C.see.ops D.B D.pullbackOfT _ (principalIdeal D.lam) qsB (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isStable_powIdeal C _ sπ _).1 D.lam_st.1 u hu).2.1 seePow seeLam
  obtain ⟨Rl, hRl, prRl⟩ := D.pr₁ u hu seeLev
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isModelCenter_unique C qs hu hRl hys] at prRl
  obtain ⟨gl, hgl⟩ := C.cn.pr_up qs qs' hys.1 hy'.1 dy'ys prRl
  obtain ⟨Ry', hRy', hy'R⟩ := exists_dominates_of_mem_normalizedBlowup hy'.1
  obtain ⟨R1, hR1, hd1⟩ := hXd' R0 hR0
  have prplev : IsPrincipalAt (Desingularization.LogRegularModels.pullback D.B'.space (pullAlong D.i' D.B.space D.uniformizerPowAddCommonValue)) zc :=
    ⟨_, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.pullback_pullAlong_eq_spanIn_singleton L D.i' D.B.F.var D.B'.F.var hRy' (L.valuation_point.cen_loc hy'.2) hy'R hgl hR1 hR0 hd1 locz hzR0 hzy⟩
  have prpQ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_pullback_pullAlong_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_pullbackOfW Fm hW)) (qp (D.isStable_levelIdeal C))).2 ⟨prpsW, prplev⟩
  have prpQs := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_pullback_pullAlong_mulIdeal_iff L C hXd' qRI hzRI.1 locz (qp (D.isStable_wallLevelIdeal Fm C hW)) (qp D.st_s')).2 ⟨prpQ, prps'⟩
  have qpQs := qp (D.isStable_wallLevelCenterIdeal Fm C hW)
  obtain ⟨y'', hy''⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter C qpQs hu'B
  have domzy : Desingularization.LogRegularModels.Dominates zc y'' := (C.cn.dom qpQs qRI hu'B hy'' hzRI).2 prpQs
  have gdQs : IsLogRegularAtCenterOnBlowup D.B.F D.wallLevelCenterIdeal u := ⟨x3, hx3, gx3⟩
  have cgQs := Fm.cubeGood D.B D.B' D.i' Unit _ _ D.cube' D.wallLevelCenterIdeal qQs u' hu'B u hr' gdQs
  have goody'' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter C qpQs hu'B cgQs.1 hy''
  have dy''x3 := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.dominates_map_of_isCube Fm D.cube' hu'B hr' qQs hx3 hy''
  obtain ⟨R'', hR'', hy''R''⟩ := exists_dominates_of_mem_normalizedBlowup hy''.1
  have locy'' := L.valuation_point.cen_loc hy''.2
  obtain ⟨R3, hMemBlowup, hx3R3⟩ := exists_dominates_of_mem_normalizedBlowup hx3.1
  have loc3 := L.valuation_point.cen_loc hx3.2
  have b3 : ∃ R ∈ D.B.space, Desingularization.LogRegularModels.Dominates x3 R := ⟨R3, hMemBlowup, hx3R3⟩
  have b'' : ∃ R ∈ D.B'.space, Desingularization.LogRegularModels.Dominates y'' R := ⟨R'', hR'', hy''R''⟩
  have tr := fun {J : Desingularization.LogRegularModels.IdealSheaf k D.B.K} {g : D.B.K} (h : IsMonomialGenerators D.B.space D.B.F.π J x3 {g}) =>
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_pullAlong L D.i' D.B.pp hXd' D.cube'.π_eq hMemBlowup loc3 hx3R3 h hR'' locy'' hy''R'' dy''x3
  have habc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 hga (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B.F.var loc3 b3 hgb hgc)
  simp only [Set.singleton_mul_singleton] at habc
  have hTM := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_principalIdeal_of_mem_monomials L D.B' hR'' locy'' hy''R''
    (pow_mem_monomials ((cf'.2.2.2.2.2.1 ()).2 R'' hR'') D.M D.M_pos)
  have hRIMS := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B'.F.var locy'' b'' (tr hgs') (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B'.F.var locy'' b'' (tr habc)
    (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_addIdeal L D.B'.F.var locy'' b'' (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isMonomialGenerators_mulIdeal L D.B'.F.var locy'' b'' hTM (tr hgb)) (tr hga)))
  have lbz := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogBlowupPoint_of_isMonomialGenerators C qpQs qRI hu'B hy'' hzRI domzy hRIMS
  have gz := C.lb.good D.B'.pp qpQs qRI hu'B hy'' hzRI goody'' lbz
  have gdsW : IsLogRegularAtCenterOnBlowup D.B.F D.pullbackOfW u := (C.see.ops D.B D.pullbackOfW D.wallLevelCenterIdeal D.wallLevelCenterIdeal qsW qQs qQs u hu).2.2.2.2.1 hEq.1
  have upW := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.pullbackOfW D.wallLevelCenterIdeal qsW qQs u' hu'B u hr' gdsW
  have upQ := C.see.up D.B D.B' D.i' Unit (fun _ => D.T) (fun _ => D.N') D.cube' D.wallLevelCenterIdeal D.pullbackOfW qQs qsW u' hu'B u hr' gdQs
  have sWW := D.isStable_pullAlong Fm (D.isStable_pullbackOfW Fm hW)
  have sQs' := D.isStable_pullAlong Fm (D.isStable_wallLevelCenterIdeal Fm C hW)
  refine ⟨zc, hzRI, gz.1, ?_, ?_⟩
  · exact C.see.trans D.B' D.roundIdeal _ D.roundPullbackOfW sRI sQs' sWW u' hu'B gz.2.1.2 (upQ.2 hEq.2)
  · exact C.see.trans D.B' D.roundPullbackOfW _ D.roundIdeal sWW sQs' sRI u' hu'B (upW.2 hEq.1) gz.2.1.1
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
