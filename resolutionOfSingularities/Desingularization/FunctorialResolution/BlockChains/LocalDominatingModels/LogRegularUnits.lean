import Desingularization.SemistableReduction.LocalDominatingModels.LogRegularUnits
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.DominationAndPullAlong
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundIdealPullback
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundIdealStability
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isLogRegular_of_isUnitIn (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (FC : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.FamilyResults k) {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K}
    {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K} {H a b c : Desingularization.LogRegularModels.IdealSheaf k A.K} {M e : ℕ}
    (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hrad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundSpace A B i T s V a b c M, Desingularization.LogRegularModels.IsUnitIn z T → Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal z := by
  intro z hz hU
  have st := hrad.st
  have stA := (C.see.st A).2.2
  have stB := (C.see.st B).2.2
  have hq := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsRoundDecreasingCodim.isStable_roundIdeal Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 M).1
  have hmod : B.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup B.space (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M)) :=
    L.model.isModel_blowup (L.model.self B.F).1 hq
  obtain ⟨⟨u, tB, -, hcz⟩, -⟩ := L.model.surj hmod hz.1
  have hcn : IsCenterOnNormalizedBlowup B.F (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal A B i T s a b c M) u z := ⟨hz.1, hcz⟩
  have hT : u.v T = 1 :=
    le_antisymm (hcz.2 T hU.1).1 (not_lt.1 fun h => (hcz.2 T hU.1).2.1 h hU)
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundIdealPullback.mem_roundSpace_iff L Fm C hcube hrad tB hcn).1 hz
  obtain ⟨-, -, -, -, -, -, -, -, ps, -⟩ :=
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundIdealPullback.isPrincipalAt_pullAlong_of_isModelCenter_roundIdeal L Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hcn
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hrad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := C.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (C.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (C.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hcube st.1
  have gdw : IsLogRegularAtCenterOnBlowup A.F s w₀ := by
    obtain ⟨y₀, hy₀V, hcy₀⟩ := hw₀V.2.2
    exact ⟨y₀, ⟨hrad.op.1 hy₀V, hcy₀⟩, hrad.good y₀ hy₀V⟩
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hcube s st.1.1 u tB w₀
    hwall₀.2.2.1 gdw).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ :=
    (Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube).2.2.2.2.2.2.1 u tB
  have ew := RoundExtendsToCube.isRestriction_unique hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := RoundExtendsToCube.exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := RoundExtendsToCube.exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hcube st.2.2.1
  have qb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hcube st.2.2.2.1
  have qabc := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_pullAlong Fm hcube (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_mulIdeal_mulIdeal C st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStable (principalIdeal (T ^ M)) := by
    rw [RoundExtendsToCube.principalIdeal_pow]; have hT' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isStable_principalIdeal Fm hcube; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_pullAlong L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pabc' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_pullAlong L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pb' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_pullAlong L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pT' := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (C.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space s)) y' :=
    (C.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := C.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := C.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := C.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := C.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundExtendsToCube.pullback_roundIdeal_eq_spanIn L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have dzy' : Desingularization.LogRegularModels.Dominates z y' := (C.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsLogBlowupPoint B.uniformizerIdeal y' z := by
    refine C.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mul_mem_mono hms (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mul_mem_mono hmc hm1)
      · exact Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mul_mem_mono hms (Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals.mul_mem_mono hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  exact (C.lb.good B.pp qs.1 hq tB hcy' hcn gy' lb1).1

end Desingularization.SemistableReduction.Cubes.ExistsRoundDecreasingCodim
