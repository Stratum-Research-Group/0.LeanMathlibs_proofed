import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.IdealOperationsSpan
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {H a b c : IdealSheaf vk A.K} {M e : ℕ} {C : EquivariantVarietyWithBoundary vk B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem pullback_wallBlowupIdeal_eq_span_pair (L : AlgebraicLemmas vk) {y' : Subalgebra vk.integer B.K} (hl : CommutativeAlgebra.IsLocalSubalgebra y') (hd : ∃ R ∈ B.variety, Dominates y' R)
    {ms mc m1 ma : B.K} (hS : pullback B.variety (pullbackIdeal i A.variety s) y' = span y' {ms})
    (hC : pullback B.variety (pullbackIdeal i A.variety (idealMul a (idealMul b c))) y' = span y' {mc})
    (h1 : pullback B.variety (idealMul (principalIdeal (T ^ M)) (pullbackIdeal i A.variety b)) y' = span y' {m1})
    (hA : pullback B.variety (pullbackIdeal i A.variety a) y' = span y' {ma}) :
    pullback B.variety (wallBlowupIdeal A B i T s a b c M) y' = span y' {ms * (mc * m1), ms * (mc * ma)} := by
  have ops := fun I J : IdealSheaf vk B.K => L.idls.pull_ops (W := B.variety) (I := I) (J := J) B.F.var hl hd
  unfold wallBlowupIdeal levelIdeal
  rw [(ops _ _).1, idealMul_eq_mul_span, hS, (ops _ _).1, idealMul_eq_mul_span, hC, (ops _ _).2.1, idealAdd_eq_sup_span, h1, hA]
  simp only [span, Submodule.span_eq]
  congr 1
  rw [← Submodule.span_union, Submodule.span_mul_span, Submodule.span_mul_span]
  congr 1
  simp [Set.singleton_mul, Set.image_insert_eq]
  exact Set.pair_comm _ _

theorem boundsIdealAt_of_val_eq_one (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
    (hR : IsBallFamilyRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf vk B.K} (hσ : c₁.IsStableIdeal C.X σ) (hσ' : B.IsStableIdeal σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) (hg : HasLogCoordinatesAtCenter C σ u) (hT : u.v T = 1) :
    B.BoundsIdealAt (pullbackIdeal i A.variety s) σ' u := by
  have tB := tube_subset_frame_tube Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hc1 := hR.set.cube
  have stA := (Cc.see.st A).2.2
  have stB := (Cc.see.st B).2.2
  obtain ⟨z, hz, hcz, hcn, ps, -, -, -⟩ := exists_center_principal_pullbackIdeal L Fm Cc h4 hR hu
  obtain ⟨S, hSProp, -⟩ := hg
  have dSz := dominates_of_isCenterOnModel L hSProp hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_mem_variety L.base L.var C.var hz
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  have hwq : (1 : ℝ) ^ M * A.idealNorm b w₀ = A.idealNorm a w₀ := by rw [← hT]; exact hwall₀.2.2.2
  obtain ⟨⟨y, hcy, pya⟩, ⟨yb, hcyb, pyb⟩, ⟨yc, hcyc, pyc⟩⟩ :=
    (hR.rad.num w₀ hw₀V 1 zero_le_one hwq).2.2.2.2.2.2 rfl
  have uq := Cc.cn.ex st.1.1 hwall₀.2.1
  obtain rfl : yb = y := uq.unique hcyb hcy
  obtain rfl : yc = yb := uq.unique hcyc hcy
  have stbc := (stA _ _ st.2.2.2.1 st.2.2.2.2).1
  have pybc := (Cc.cn.pr_mul st.1.1 st.2.2.2.1.1 st.2.2.2.2.1 hcy.1).2 ⟨pyb, pyc⟩
  have pyabc := (Cc.cn.pr_mul st.1.1 st.2.2.1.1 stbc.1 hcy.1).2 ⟨pya, pybc⟩
  have qs := isStableIdeal_pullbackIdeal Fm hc1 st.1
  obtain ⟨y', hcy', gy'⟩ := (Fm.cubeGood A B i Unit (fun _ => T) (fun _ => N) hc1 s st.1.1 u tB w₀
    hwall₀.2.2.1 (hasLogCoordinatesAtCenter_of_mem_tube hR hw₀V)).1
  obtain ⟨w₁, -, hr1, -, -, hdom⟩ := (Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hc1).2.2.2.2.2.2.1 u tB
  have ew := eq_of_isRestriction hr1 hwall₀.2.2.1
  subst ew
  have dyy := hdom s st.1.1 yc y' hcy hcy'
  have hly := L.valuation_point.cen_loc hcy.2
  have hly' := L.valuation_point.cen_loc hcy'.2
  have hy := exists_dominates_of_mem_normalizedBlowup hcy.1
  have hy' := exists_dominates_of_mem_normalizedBlowup hcy'.1
  obtain ⟨R3, h3, d3⟩ := hy'
  have qa := isStableIdeal_pullbackIdeal Fm hc1 st.2.2.1
  have qb := isStableIdeal_pullbackIdeal Fm hc1 st.2.2.2.1
  have qabc := isStableIdeal_pullbackIdeal Fm hc1 (isStableIdeal_idealMul_idealMul Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2)
  have qT : B.IsStableIdeal (principalIdeal (T ^ M)) := by
    rw [principalIdeal_pow]; have hT' := isStableIdeal_principalIdeal Fm hc1; exact (stB _ _ hT' hT').2.2 M
  have q1 := (stB _ _ qT qb).1
  have pa' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pya
  have pb' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pyb
  have pabc' := isPrincipalAt_pullback_pullbackIdeal L hc1 hly hy hly' ⟨R3, h3, d3⟩ dyy pyabc
  have pT' := isPrincipalAt_pullback_principalIdeal_pow (T := T) L hly' h3 d3 M
  have p1' := (Cc.cn.pr_mul qs.1 qT.1 qb.1 hcy'.1).2 ⟨pT', pb'⟩
  have ps' : IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety s)) y' :=
    (Cc.cn.dom qs.1 qs.1 tB hcy' hcy').1 ⟨le_rfl, subset_rfl⟩
  obtain ⟨ms, hms, hS, -⟩ := Cc.cn.pr_mono qs.1 qs.1 hcy'.1 ps'
  obtain ⟨mc, hmc, hC, -⟩ := Cc.cn.pr_mono qs.1 qabc.1 hcy'.1 pabc'
  obtain ⟨m1, hm1, h1, -⟩ := Cc.cn.pr_mono qs.1 q1.1 hcy'.1 p1'
  obtain ⟨ma, hma, hA, -⟩ := Cc.cn.pr_mono qs.1 qa.1 hcy'.1 pa'
  have hround := pullback_wallBlowupIdeal_eq_span_pair L hly' ⟨R3, h3, d3⟩ hS hC h1 hA
  have hq : B.F.IsAdmissibleIdeal B.variety (wallBlowupIdeal A B i T s a b c M) := hR.set.loc.st.1
  have dzy' : Dominates z y' := (Cc.cn.dom qs.1 hq tB hcy' hcn).2 ps
  have lb1 : IsPointOfLogBlowup B.boundaryIdeal y' z := by
    refine Cc.lb.mono (T := {ms * (mc * m1), ms * (mc * ma)}) qs.1 hq tB hcy' hcn dzy' ?_ ?_
    · intro x hx
      rcases hx with rfl | rfl
      · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hms (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hmc hm1)
      · exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hms (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.BoundaryStrata.MonomialIdeals.mul_mem_monomials hmc hma)
    · rw [hround]; exact L.icl.span.2.1
  let A' : LocalizedFrame vk := ofFrameOfChain C c₀ hR.pp
  have qone : C.IsAdmissibleIdeal C.X (fun R => (R : Set B.K)) := (Cc.see.st A').1.1
  have cnone := (isCenterOnModel_wallBlowupIdeal_iff h4 hR hu z).2.1 ⟨hz, hcz⟩
  obtain ⟨m, hm, hball⟩ := hR.app
  obtain ⟨idx, hidx⟩ := m.cover z hz
  have hpAt : m.p idx ∈ m.presentationsAt z := ⟨idx, rfl, z, hidx, le_rfl, subset_rfl⟩
  have hpT : (m.p idx).T = T := by
    obtain ⟨⟨R₁, -, hb⟩, -⟩ := hball z hz _ hpAt; exact hb.1
  have hTz : T ∈ monomials B.boundaryIdeal z := mem_monomials_of_dominates L Fm hc1 h'' hlz dz
  have hUz : IsUnitIn z T := by
    have h' := (hcz.2 T hTz.1).2
    by_contra hn
    have := h'.2 hn
    rw [hT] at this; exact lt_irrefl _ this
  have cod := (L.codimBoundBlowupGoodLocus B.K B.j C C.X C.X c₁ (L.model.self C).1
    ⟨subset_rfl, fun _ hR' => L.var.pt C.var hR'⟩ C.inv u hu).2.2 z hz hcz
    ⟨m, by rw [hm]; exact List.mem_append_right _ (List.mem_singleton_self _), m.p idx, hpAt, by rw [hpT]; exact hUz⟩
  have hmono : integralClosureIdeal z (σ z) = span z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z) := cod.2 σ hσ
  have hicl : integralClosureIdeal z (pullback C.X σ z) = integralClosureIdeal z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z) := by
    rw [L.idls.pull_self C.var hσ.1.1 hz]
    calc integralClosureIdeal z (σ z) = integralClosureIdeal z (integralClosureIdeal z (σ z)) := L.icl.span.2.2.2.symm
      _ = integralClosureIdeal z (span z (integralClosureIdeal z (σ z) ∩ monomials (pullback C.X C.π) z)) := congrArg (integralClosureIdeal z) hmono
      _ = _ := L.icl.span.2.1
  have lb2C : IsPointOfLogBlowup (pullback C.X C.π) z S :=
    Cc.lb.mono (F := C) qone hσ.1 hu cnone hSProp dSz Set.inter_subset_right hicl
  have pez : pullback C.X C.π z = B.boundaryIdeal z := pullback_boundaryIdeal_eq_of_dominates Fm hR hlz ⟨z, hz, le_rfl, subset_rfl⟩
  have lb2 := (isPointOfLogBlowup_congr pez).1 lb2C
  have lb3 := Cc.lb.trans B.pp qs.1 hcy'.1 gy' lb1 lb2
  exact (Cc.lb.good B.pp qs.1 hσ'.1 tB hcy' ((hc S).1 hSProp) gy' lb3).2.1.1

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallBlowupCompatibleWithCube
