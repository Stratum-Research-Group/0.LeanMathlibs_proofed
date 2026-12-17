import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.OneVariableCubePullbacks
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.WallBlowupStableIdeals
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem hasLogCoordinates_of_isUnitIn (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (FC : FamilyLemmas vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K}
    {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K} {H a b c : IdealSheaf vk A.K} {M e : ℕ}
    (hcube : IsCubeInOneVariable A B i T N) (hrad : IsRadiusFunction A s V H a b c M e) :
    ∀ z ∈ wallBlowup A B i T s V a b c M, IsUnitIn z T → HasLogCoordinates B.boundaryIdeal z := by
  intro z hz hU
  have st := hrad.st
  have stA := (C.see.st A).2.2
  have stB := (C.see.st B).2.2
  have hq := (isStableIdeal_wallBlowupIdeal Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 M).1
  have hmod : B.F.IsAdmissibleBlowup (normalizedBlowup B.variety (wallBlowupIdeal A B i T s a b c M)) :=
    L.model.isModel_normalizedBlowup (L.model.self B.F).1 hq
  obtain ⟨⟨u, tB, -, hcz⟩, -⟩ := L.model.surj hmod hz.1
  have hcn : IsCenterOnModel B.F (wallBlowupIdeal A B i T s a b c M) u z := ⟨hz.1, hcz⟩
  have hT : u.v T = 1 :=
    le_antisymm (hcz.2 T hU.1).1 (not_lt.1 fun h => (hcz.2 T hU.1).2.1 h hU)
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (PullbackIdeal.mem_wallBlowup_iff_liesOverOnWall L Fm C hcube hrad tB hcn).1 hz
  obtain ⟨-, -, -, -, -, -, -, -, ps, -⟩ :=
    PullbackIdeal.isPrincipalAt_of_isCenterOnModel L Fm C hcube st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2 hcn
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hrad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := C.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (C.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (C.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := WallBlowupCompatibleWithCube.isStableIdeal_pullbackIdeal Fm hcube st.1
  have gdw : HasLogCoordinatesAtCenter A.F s w₀ := by
    obtain ⟨y₀, hy₀V, hcy₀⟩ := hw₀V.2.2
    exact ⟨y₀, ⟨hrad.op.1 hy₀V, hcy₀⟩, hrad.good y₀ hy₀V⟩
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hcube s st.1.1 u tB w₀
    hwall₀.2.2.1 gdw).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ :=
    (Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube).2.2.2.2.2.2.1 u tB
  have ew := WallBlowupCompatibleWithCube.eq_of_isRestriction hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := WallBlowupCompatibleWithCube.exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := WallBlowupCompatibleWithCube.exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := WallBlowupCompatibleWithCube.isStableIdeal_pullbackIdeal Fm hcube st.2.2.1
  have qb := WallBlowupCompatibleWithCube.isStableIdeal_pullbackIdeal Fm hcube st.2.2.2.1
  have qabc := WallBlowupCompatibleWithCube.isStableIdeal_pullbackIdeal Fm hcube (WallBlowupCompatibleWithCube.isStableIdeal_idealMul_idealMul C st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStableIdeal (principalIdeal (T ^ M)) := by
    rw [WallBlowupCompatibleWithCube.principalIdeal_pow]; have hT' := WallBlowupCompatibleWithCube.isStableIdeal_principalIdeal Fm hcube; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := WallBlowupCompatibleWithCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pabc' := WallBlowupCompatibleWithCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pb' := WallBlowupCompatibleWithCube.isPrincipalAt_pullback_pullbackIdeal L hcube hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pT' := WallBlowupCompatibleWithCube.isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (C.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety s)) y' :=
    (C.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := C.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := C.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := C.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := C.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := WallBlowupCompatibleWithCube.pullback_wallBlowupIdeal_eq_span_pair L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have dzy' : Dominates z y' := (C.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsPointOfLogBlowup B.boundaryIdeal y' z := by
    refine C.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hms (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hmc hm1)
      · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hms (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  exact (C.lb.good B.pp qs.1 hq tB hcy' hcn gy' lb1).1

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsWallBlowupCodimLE
