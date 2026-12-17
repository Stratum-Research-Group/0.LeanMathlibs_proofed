import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealPullback
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.PullbackIdeal
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RoundIdealStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isLogRegular_of_isUnitIn (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (FC : FamilyHypotheses k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K} {H a b c : IdealSheaf k A.K} {M e : ℕ}
    (hcube : IsCubeOneVariable A B i T N) (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ roundSpace A B i T s V a b c M, IsUnitIn z T → IsLogRegular B.boundaryIdeal z ∧
      ∃ u ∈ B.F.tube B.space, ∃ y', u.HasCenterOn z ∧ IsCenterOnBlowup B.F (pullbackIdeal i A.space s) u y' ∧ IsLogBlowupPoint B.boundaryIdeal y' z := by
  intro z hz hU
  have st := hrad.st
  have stA := (C.see.st A).2.2
  have stB := (C.see.st B).2.2
  have hq := (isStable_roundIdeal Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 M).1
  have hmod : B.F.IsNormalizedBlowup (normalizedBlowup B.space (roundIdeal A B i T s a b c M)) := L.model.isModel_normalizedBlowup (L.model.self B.F).1 hq
  obtain ⟨⟨u, tB, -, hcz⟩, -⟩ := L.model.surj hmod hz.1
  have hcn : IsCenterOnBlowup B.F (roundIdeal A B i T s a b c M) u z := ⟨hz.1, hcz⟩
  have hT : u.v T = 1 :=
    le_antisymm (hcz.2 T hU.1).1 (not_lt.1 fun h => (hcz.2 T hU.1).2.1 h hU)
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (PullbackIdeals.mem_roundSpace_iff_exists_isOverWall L Fm C hcube hrad tB hcn).1 hz
  obtain ⟨-, -, -, -, -, -, -, -, ps, -⟩ :=
    PullbackIdeals.isPrincipalAt_of_isCenterOnModel_roundIdeal L Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hcn
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hrad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := C.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (C.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (C.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := RoundOnCube.isStable_pullbackIdeal Fm hcube st.1
  have gdw : IsLogRegularAtCenter A.F s w₀ := by
    obtain ⟨y₀, hy₀V, hcy₀⟩ := hw₀V.2.2
    exact ⟨y₀, ⟨hrad.op.1 hy₀V, hcy₀⟩, hrad.good y₀ hy₀V⟩
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hcube s st.1.1 u tB w₀
    hwall₀.2.2.1 gdw).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ := (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube).2.2.2.2.2.2.1 u tB
  have ew := RoundOnCube.isRestriction_unique hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := RoundOnCube.exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := RoundOnCube.exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := RoundOnCube.isStable_pullbackIdeal Fm hcube st.2.2.1
  have qb := RoundOnCube.isStable_pullbackIdeal Fm hcube st.2.2.2.1
  have qabc := RoundOnCube.isStable_pullbackIdeal Fm hcube (RoundOnCube.isStable_mulIdeal_mulIdeal C st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStable (principalIdeal (T ^ M)) := by
    rw [RoundOnCube.principalIdeal_pow]; have hT' := RoundOnCube.isStable_principalIdeal Fm hcube; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pabc' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pb' := RoundOnCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pT' := RoundOnCube.isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (C.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (pullback B.space (pullbackIdeal i A.space s)) y' :=
    (C.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := C.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := C.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := C.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := C.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := RoundOnCube.pullback_roundIdeal_eq_spanIn L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have dzy' : Dominates z y' := (C.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsLogBlowupPoint B.boundaryIdeal y' z := by
    refine C.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hm1)
      · exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hms (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.mul_mem_monomials hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  exact ⟨(C.lb.good B.pp qs.1 hq tB hcy' hcn gy' lb1).1, u, tB, y', hcz, hcy', lb1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
