import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.MonomialsOfSpace
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {H a b c : IdealSheaf k A.K} {M e : ℕ} {C : TorusVarietyWithBoundary k B.K B.j} {c₀ c₁ : PresentationChain C C.X}

theorem mem_monomials_of_dominates (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (hc : IsCubeOneVariable A B i T N) {R'' S : Subalgebra k B.K} (h'' : R'' ∈ B.space)
    (hlS : BirationalSubalgebras.IsLocalSubalgebra S) (dS : Dominates S R'') : T ∈ monomials B.boundaryIdeal S := by
  refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals.monomials_subset_of_le dS.1 ?_ (mem_monomials_of_mem_space L Fm hc h'')
  show pullback B.F.X B.F.π S = spanIn S (pullback B.F.X B.F.π R'')
  rw [L.idls.pull_at B.F.var h'' hlS dS, L.idls.pull_self B.F.var B.F.idl h'']

theorem isLogRegularAtCenter_of_mem_tube (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {x : A.Point} (hx : x ∈ A.F.tube V) : IsLogRegularAtCenter A.F s x := by
  obtain ⟨y, hyV, hcy⟩ := hx.2.2
  exact ⟨y, ⟨hR.rad.op.1 hyV, hcy⟩, hR.rad.good y hyV⟩

theorem ballSup_pullbackIdeal_le (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter C σ u)
    {w : A.Point} (hw : IsRestriction i u w) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ballSup B.F σ' (pullbackIdeal i A.space H) r u ≤ A.idealNorm c w * u.v T ^ e := by
  have tB := tube_subset_frame_tube Fm hR hu
  have rt := h4 A B i T N s V H a b c M e C c₀ c₁ hR
  have st := hR.rad.st
  have hJ := isStable_pullbackIdeal Fm hR.set.cube st.2.1
  obtain ⟨z, hz, hcz, hcn, -, pa, pb, pabc⟩ := exists_center_isPrincipalAt_pullback L Fm Cc h4 hR hu
  obtain ⟨S, hS, gS⟩ := (isLogRegularAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  have dSz := dominates_of_isCenterOnModel L ((hc S).2 hS) hz hcz
  obtain ⟨R'', h'', dz⟩ := exists_dominates_of_mem_normalizedBlowup hcn.1
  have hlz := isLocalSubalgebra_of_isNormalSeparatedVariety L.base L.var C.var hz
  have hlS := L.valuation_point.cen_loc hS.2
  have hZS := monomials_subset_of_dominates L h'' hlz hlS dz dSz
  obtain ⟨η, hηt, R', hcR', -, -, hR'eq, hm, hnorm⟩ :=
    Cc.ballPt B.K B.j B.F σ' B.pp hσ'.1 u tB S hS gS r hr0 hr1.le
  rw [hR'eq hr1] at hcR'
  have hηz : η.HasCenterOn z := hasCenter_of_dominates hcR'.2 dSz
  have hηC : η ∈ C.tube C.X := by rw [tube_eq_frame_tube Fm hR]; exact ⟨hηt.1, hηt.2.1, z, hz, hηz⟩
  obtain ⟨w', hw'V, hwall'⟩ := (rt.2.2.1 η).1 hηC
  obtain ⟨w₀, hw₀V, hwall₀⟩ := (rt.2.2.1 u).1 hu
  obtain rfl := isRestriction_unique hwall₀.2.2.1 hw
  have hnumA := hR.rad.num w' hw'V (η.v T) (η.nonneg T) hwall'.2.2.2
  obtain ⟨-, -, -, -, -, hbs0, -, hmonoA, -, -⟩ :=
    (Cc.num A.K A.j A.F s H st.1.1 st.2.1.1 w' hwall'.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw'V)
  have hT : η.v T = u.v T := hm T (mem_monomials_of_dominates L Fm hR.set.cube h'' hlS (dominates_trans dSz dz))
  have e_a := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.1 pa
  have e_b := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1 st.2.2.2.1 pb
  have e_abc := idealNorm_eq_of_isPrincipalAt Fm Cc hR hcn.1 hZS tB hηt hcz hηz hm hwall₀.2.2.1 hwall'.2.2.1
    (isStable_mulIdeal_mulIdeal Cc st.2.2.1 st.2.2.2.1 st.2.2.2.2) pabc
  have stbc := ((Cc.see.st A).2.2 _ _ st.2.2.2.1 st.2.2.2.2).1
  have mul_w : ∀ x : A.Point, (∃ R ∈ A.space, x.HasCenterOn R) →
      A.idealNorm (mulIdeal a (mulIdeal b c)) x = A.idealNorm a x * (A.idealNorm b x * A.idealNorm c x) := fun x hx => by
    show idealNorm A.space _ x = idealNorm A.space a x * (idealNorm A.space b x * idealNorm A.space c x)
    rw [(L.valuation_point.norm_ops A.F.var st.2.2.1.1.1 stbc.1.1 hx).1, (L.valuation_point.norm_ops A.F.var st.2.2.2.1.1.1 st.2.2.2.2.1.1 hx).1]
  have h1 := mul_w w' hwall'.2.1.2.2
  have h2 := mul_w w₀ hwall₀.2.1.2.2
  rw [e_abc, e_a, e_b] at h1
  have numw := (Cc.num A.K A.j A.F s a st.1.1 st.2.2.1.1 w₀ hwall₀.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw₀V)
  have numb := (Cc.num A.K A.j A.F s b st.1.1 st.2.2.2.1.1 w₀ hwall₀.2.1).2 (isLogRegularAtCenter_of_mem_tube hR hw₀V)
  have ec : A.idealNorm c w' = A.idealNorm c w₀ :=
    mul_left_cancel₀ (ne_of_gt numb.2.1) (mul_left_cancel₀ (ne_of_gt numw.2.1) (h1.symm.trans h2))
  calc ballSup B.F σ' (pullbackIdeal i A.space H) r u = idealNorm B.space (pullbackIdeal i A.space H) η := ((hnorm _ hJ.1).1).symm
    _ = A.idealNorm H w' := idealNorm_pullbackIdeal Fm hR.set.cube hηt hwall'.2.2.1 st.2.1.1.1
    _ ≤ ballSup A.F s H (η.v T) w' := by
      show idealNorm A.F.X H w' ≤ _
      rw [← hbs0]
      exact hmonoA 0 _ le_rfl (η.nonneg T) hnumA.1
    _ = A.idealNorm c w' * (η.v T) ^ e := hnumA.2.2.2.2.1
    _ = A.idealNorm c w₀ * u.v T ^ e := by rw [ec, hT]

theorem maxDerivNorm_pred_eq_ballSup_one (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (Cc : OrderCalculus k) (h4 : RoundTubeProperties k)
    (hR : IsBallRound A B i T N s V H a b c M e C c₀ c₁) {σ σ' : IdealSheaf k B.K} (hσ : c₁.IsStableIdeal C.X σ) (hσ' : B.IsStable σ')
    {u : B.Point} (hu : u ∈ C.tube C.X) (hc : ∀ R, IsCenterOnBlowup C σ u R ↔ IsCenterOnBlowup B.F σ' u R) (hg : IsLogRegularAtCenter C σ u) :
    ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
      maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u = ballSup B.F σ' (pullbackIdeal i A.space H) 1 u := by
  intro w hw n hn hEq
  have tB := tube_subset_frame_tube Fm hR hu
  have st := hR.rad.st
  have hJ := isStable_pullbackIdeal Fm hR.set.cube st.2.1
  have hlow := Fm.ballDn A B i T N s V C c₀ _ c₁ hR.set hR.app σ hσ u hu hg w hw H st.2.1.1 n
  rw [maxDerivNorm_congr n hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h) (fun R h => pullback_pullback_eq_of_isCenterOnModel L Fm hR h _)] at hlow
  have hg' := (isLogRegularAtCenter_congr hc (fun R h => pullback_boundaryIdeal_eq_of_isCenterOnModel L Fm hR h)).1 hg
  obtain ⟨-, -, hmon, hle, -, -, -, -, hsup, -⟩ := (Cc.num B.K B.j B.F σ' (pullbackIdeal i A.space H) hσ'.1 hJ.1 u tB).2 hg'
  have hup : ballSup B.F σ' (pullbackIdeal i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e :=
    hsup _ (fun r hr0 hr1 => ballSup_pullbackIdeal_le L Fm Cc h4 hR hσ' hu hc hg hw hr0 hr1)
  have hm : maxDerivNorm B.F σ' (pullbackIdeal i A.space H) n u ≤ maxDerivNorm B.F σ' (pullbackIdeal i A.space H) (e - 1) u := hmon (by omega)
  apply le_antisymm (hle _)
  calc ballSup B.F σ' (pullbackIdeal i A.space H) 1 u ≤ A.idealNorm c w * u.v T ^ e := hup
    _ = maxDerivNorm A.F s H n w * u.v T ^ n := hEq.symm
    _ ≤ maxDerivNorm B.F σ' (pullbackIdeal i A.space H) n u := hlow
    _ ≤ _ := hm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.RoundOnCube
