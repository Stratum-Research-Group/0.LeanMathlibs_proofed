import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.IdealNormPullback
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace HasPointwisePrincipalizationSuccOfLower
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def ExtendsStableIdeal (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b H c : IdealSheaf vk A.K) (e : ℕ) (C : EquivariantVarietyWithBoundary vk B.K B.j)
    (c₀ : PresentationChain C C.X) (σ σ' : IdealSheaf vk B.K) : Prop :=
  B.IsStableIdeal σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnModel C σ u R ↔ IsCenterOnModel B.F σ' u R) ∧
    (HasLogCoordinatesAtCenter C σ u ↔ HasLogCoordinatesAtCenter B.F σ' u) ∧ (∀ σ₂, c₀.IsStableIdeal C.X σ₂ → PointwiseEquivalent C σ σ₂ u → ∀ σ₂', B.IsStableIdeal σ₂' →
      (∀ R, IsCenterOnModel C σ₂ u R ↔ IsCenterOnModel B.F σ₂' u R) → B.EquivalentAt σ' σ₂' u) ∧
    (HasLogCoordinatesAtCenter C σ u → B.BoundsIdealAt σ' (pullbackIdeal i A.variety s) u ∧ B.BoundsIdealAt σ' (pullbackIdeal i A.variety a) u ∧ B.BoundsIdealAt σ' (pullbackIdeal i A.variety b) u ∧
      (u.v T = 1 → B.BoundsIdealAt (pullbackIdeal i A.variety s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxTaylorCoeffNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxTaylorCoeffNorm B.F σ' (pullbackIdeal i A.variety H) (e - 1) u = supNormOnBall B.F σ' (pullbackIdeal i A.variety H) 1 u)

structure RoundData (A B : LocalizedFrame vk) (i : A.K →ₐ[k] B.K) (T : B.K) (N ν : ℕ) (I a b : IdealSheaf vk A.K) where
  s : IdealSheaf vk A.K
  s₂ : IdealSheaf vk A.K
  aG : IdealSheaf vk A.K
  bG : IdealSheaf vk A.K
  cG : IdealSheaf vk A.K
  d : ℕ
  V : ModelSpace vk A.K
  C : EquivariantVarietyWithBoundary vk B.K B.j
  c₀ : PresentationChain C C.X
  c₁ : PresentationChain C C.X
  σ : IdealSheaf vk B.K
  σ' : IdealSheaf vk B.K
  hs : A.IsStableIdeal s
  hs₂ : A.IsStableIdeal s₂
  lref : IsLogRefinement A.F s s₂
  rad : IsRadiusFunction A s₂ V (idealMul I (idealPow s d)) aG bG cG (ν + 1).factorial (ν + 1)
  prV : ∀ y ∈ V, IsPrincipalAt (pullback A.variety (idealMul a b)) y ∧ IsPrincipalAt (pullback A.variety bG) y ∧ IsPrincipalAt (pullback A.variety cG) y ∧
    IsPrincipalAt (pullback A.variety s) y
  tubeV : ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt s (idealMul a b) w → maxTaylorCoeffNorm A.F s I (ν + 1) w = supNormOnBall A.F s I 1 w → w ∈ A.F.tube V
  gam : ∀ w ∈ A.F.tube V, 0 < gammaRadius A s₂ I (ν + 1) w ∧
    gammaRadius A s₂ I (ν + 1) w ^ (ν + 1).factorial * A.idealNorm bG w = A.idealNorm aG w ∧
    (A.BoundsIdealAt s₂ I w → gammaRadius A s₂ I (ν + 1) w = 1) ∧
    ∃ n < ν + 1, maxTaylorCoeffNorm A.F s₂ (idealMul I (idealPow s d)) n w * gammaRadius A s₂ I (ν + 1) w ^ n =
      A.idealNorm cG w * gammaRadius A s₂ I (ν + 1) w ^ (ν + 1)
  hN : ∀ w ∈ A.F.normalizedTube, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ gammaRadius A s₂ I (ν + 1) w
  round : IsBallFamilyRound A B i T N s₂ V (idealMul I (idealPow s d)) aG bG cG (ν + 1).factorial (ν + 1) C c₀ c₁
  hσ : c₁.IsStableIdeal C.X σ
  ext : ExtendsStableIdeal A B i T s₂ aG bG (idealMul I (idealPow s d)) cG (ν + 1) C c₀ σ σ'

section
variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf vk A.K}
include L Fm Cc h4

theorem mem_tube_and_equivalentAt_refinedModel (M : RoundData A B i T N ν I a b) (hI : A.IsStableIdeal I) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.BoundsIdealAt M.s a w ∧ A.BoundsIdealAt M.s b w ∧ maxTaylorCoeffNorm A.F M.s I (ν + 1) w = supNormOnBall A.F M.s I 1 w) :
    w ∈ A.F.tube M.V ∧ HasLogCoordinatesAtCenter A.F M.s w ∧ HasLogCoordinatesAtCenter A.F M.s₂ w ∧ A.EquivalentAt M.s M.s₂ w ∧ A.BoundsIdealAt M.s₂ a w ∧ A.BoundsIdealAt M.s₂ b w ∧
      (A.BoundsIdealAt M.s I w → A.BoundsIdealAt M.s₂ I w) := by
  have hwt := hw.1
  have hab : A.BoundsIdealAt M.s (idealMul a b) w := ((Cc.see.ops A M.s a b M.hs.1 ha.1 hb.1 w hwt).1).2 ⟨hO.1, hO.2.1⟩
  have hV := M.tubeV w hwt hab hO.2.2
  have hg : HasLogCoordinatesAtCenter A.F M.s w := hasLogCoordinatesAtCenter_of_boundsIdealAt Cc A M.hs ha hwt hO.1
  obtain ⟨he, hg2⟩ := equivalentAt_and_hasLogCoordinatesAtCenter_of_isLogRefinement Cc A M.hs M.hs₂ M.lref hwt hg
  exact ⟨hV, hg, hg2, he, Cc.see.trans A _ _ _ M.hs₂ M.hs ha w hwt he.2 hO.1,
    Cc.see.trans A _ _ _ M.hs₂ M.hs hb w hwt he.2 hO.2.1,
    fun h => Cc.see.trans A _ _ _ M.hs₂ M.hs hI w hwt he.2 h⟩

theorem exists_isRestriction_toFun_eq_gammaRadius (M : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hV : w ∈ A.F.tube M.V) :
    ∃ u ∈ B.F.tube B.variety, IsRestriction i u w ∧ u.v T = gammaRadius A M.s₂ I (ν + 1) w := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨g0, geq, -, -⟩ := M.gam w hV
  have g1 := (M.rad.num w hV _ g0.le geq).1
  have e : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
  obtain ⟨u, hu, hr, hv⟩ := CF.2.2.2.2.2.2.2.1 w hw.1 (fun _ => gammaRadius A M.s₂ I (ν + 1) w)
    (fun _ => ⟨by rw [e]; exact M.hN w hw hV, g1⟩)
  exact ⟨u, hu, hr, hv ()⟩

theorem isPrincipalAtCenter_extendedIdeal (M : RoundData A B i T N ν I a b) {u : B.Point} (hu : u ∈ M.C.tube M.C.X) (hub : u ∈ B.F.tube B.variety)
    {J' : IdealSheaf vk B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety J') z) : IsPrincipalAtCenter B.F M.σ' J' u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex M.ext.1.1 hub
  have hRC := ((M.ext.2 u hu).1 R).2 hR
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hRC.1
  have hloc := M.round.set.loc
  exact ⟨R, hR, Cc.cn.pr_up hloc.st.1 M.ext.1.1 (hloc.op.1 hz) hR.1 hd (hJ z hz)⟩

theorem mem_normalizedTube_and_wall_of_isRestriction (M : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (hI : A.IsStableIdeal I) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.BoundsIdealAt M.s a w ∧ A.BoundsIdealAt M.s b w ∧ maxTaylorCoeffNorm A.F M.s I (ν + 1) w = supNormOnBall A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.variety) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A M.s₂ I (ν + 1) w) :
    u ∈ B.F.normalizedTube ∧ u ∈ M.C.tube M.C.X ∧ u ∈ M.C.normalizedTube ∧
    LiesOverOnWall A B i T (ν + 1).factorial M.aG M.bG u w ∧
    (HasLogCoordinatesAtCenter M.C M.σ u → HasLogCoordinatesAtCenter B.F M.σ' u ∧ B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety a) u ∧ B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety b) u ∧
      maxTaylorCoeffNorm B.F M.σ' (pullbackIdeal i A.variety I) ν u = supNormOnBall B.F M.σ' (pullbackIdeal i A.variety I) 1 u ∧
      B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety M.aG) u ∧ B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety M.bG) u ∧ B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety M.s₂) u ∧
      (A.BoundsIdealAt M.s I w → u.v T = 1 ∧ B.BoundsIdealAt (pullbackIdeal i A.variety M.s₂) M.σ' u ∧ B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety I) u)) := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := mem_tube_and_equivalentAt_refinedModel L Fm Cc h4 M hI ha hb hw hO
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  obtain ⟨g0, geq, g1, ⟨n0, hn0, hn0e⟩⟩ := M.gam w hV
  obtain ⟨w', -, hr', hπ, -, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have hBL : u ∈ B.F.normalizedTube := ⟨hub, hπ.trans hw.2⟩
  have hwall : LiesOverOnWall A B i T (ν + 1).factorial M.aG M.bG u w' := ⟨hub, hw.1, hr, by rw [hv]; exact geq⟩
  have hCt : u ∈ M.C.tube M.C.X := (RT.2.2.1 u).2 ⟨w', hV, hwall⟩
  have hCL : u ∈ M.C.normalizedTube := by rw [RT.2.1]; exact ⟨hBL, hCt⟩
  refine ⟨hBL, hCt, hCL, hwall, fun hgd => ?_⟩
  have E := M.ext.2 u hCt
  have hgd' : HasLogCoordinatesAtCenter B.F M.σ' u := E.2.1.1 hgd
  obtain ⟨e1, e2, e3, e4, e5⟩ := E.2.2.2 hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStableIdeal J → B.IsStableIdeal (pullbackIdeal i A.variety J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStableIdeal s → A.IsStableIdeal J → HasLogCoordinatesAtCenter A.F s w' → (B.BoundsIdealAt (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u ↔ A.BoundsIdealAt s J w') :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w' hr hgs
  have tr : ∀ J, A.IsStableIdeal J → A.BoundsIdealAt M.s₂ J w' → B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety J) u := fun J hJ h =>
    Cc.see.trans B _ _ _ hσ' (stP _ M.hs₂) (stP _ hJ) u hub e1 ((up _ _ M.hs₂ hJ hg2).2 h)
  have hord := e5 w' hr n0 hn0 (by rw [hv]; exact hn0e)
  simp only [Nat.add_sub_cancel] at hord
  set G := idealPow M.s M.d with hG
  have hGst : A.IsStableIdeal G := ((Cc.see.st A).2.2 _ _ M.hs M.hs).2.2 M.d
  have hpull := pullback_pullbackIdeal_idealMul L A B i I G
  have dn_eq : ∀ n, maxTaylorCoeffNorm B.F M.σ' (pullbackIdeal i A.variety (idealMul I G)) n u = maxTaylorCoeffNorm B.F M.σ' (idealMul (pullbackIdeal i A.variety I) (pullbackIdeal i A.variety G)) n u :=
    fun n => by unfold maxTaylorCoeffNorm; rw [hpull]
  have bs_eq : ∀ r, supNormOnBall B.F M.σ' (pullbackIdeal i A.variety (idealMul I G)) r u = supNormOnBall B.F M.σ' (idealMul (pullbackIdeal i A.variety I) (pullbackIdeal i A.variety G)) r u :=
    fun r => by unfold supNormOnBall; rw [hpull]
  rw [dn_eq, bs_eq] at hord
  have hprG : IsPrincipalAtCenter B.F M.σ' (pullbackIdeal i A.variety G) u := by
    refine isPrincipalAtCenter_extendedIdeal L Fm Cc h4 M hCt hub (RT.2.2.2.2.2.1 G hGst.1 fun y hy => ?_)
    exact isPrincipalAt_pullback_idealPow Cc A M.hs M.hs₂ (M.rad.op.1 hy) (M.prV y hy).2.2.2 M.d
  have DN := Cc.num B.K B.j B.F M.σ' (pullbackIdeal i A.variety I) hσ'.1 (stP _ hI).1 u hub
  have DG := Cc.num B.K B.j B.F M.σ' (pullbackIdeal i A.variety G) hσ'.1 (stP _ hGst).1 u hub
  have gpos : 0 < idealNorm B.F.X (pullbackIdeal i A.variety G) u := (DG.2 hgd').2.1
  have hmul := (DN.2 hgd').2.2.2.2.2.2.2.2.2 (pullbackIdeal i A.variety G) B.pp (stP _ hGst).1 hprG
  rw [hmul.1, hmul.2 1 zero_le_one le_rfl] at hord
  have hordI := mul_right_cancel₀ gpos.ne' hord
  refine ⟨hgd', tr a ha hs2a, tr b hb hs2b, hordI, e2, e3, e1, fun hsI => ?_⟩
  have hI2 := hs2I hsI
  have hT1 : u.v T = 1 := by rw [hv]; exact g1 hI2
  exact ⟨hT1, e4 hT1, tr I hI hI2⟩

theorem wallSeen_and_boundsIdealAt_of_isSlice (M : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (hI : A.IsStableIdeal I) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hO : A.BoundsIdealAt M.s a w ∧ A.BoundsIdealAt M.s b w ∧ maxTaylorCoeffNorm A.F M.s I (ν + 1) w = supNormOnBall A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.variety) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A M.s₂ I (ν + 1) w)
    (hgd : HasLogCoordinatesAtCenter M.C M.σ u) {tp : IdealSheaf vk B.K} (htp : B.IsStableIdeal tp)
    (hOut : B.BoundsIdealAt tp (pullbackIdeal i A.variety I) u ∧ B.BoundsIdealAt tp M.σ' u ∧ (B.BoundsIdealAt M.σ' (pullbackIdeal i A.variety I) u → B.BoundsIdealAt M.σ' tp u))
    {r : IdealSheaf vk A.K} (hsl : IsSlice A B i T (ν + 1).factorial M.aG M.bG tp r) :
    WallDetectedByIdeal A B i T (ν + 1).factorial M.aG M.bG tp u w ∧
    (A.BoundsIdealAt r I w ∧ A.BoundsIdealAt r M.s w ∧ (A.BoundsIdealAt M.s I w → A.BoundsIdealAt M.s r w)) := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := mem_tube_and_equivalentAt_refinedModel L Fm Cc h4 M hI ha hb hw hO
  obtain ⟨-, -, -, hwall, H⟩ := mem_normalizedTube_and_wall_of_isRestriction L Fm Cc h4 M hcube hI ha hb hw hO hub hr hv
  obtain ⟨hgd', -, -, -, e2, e3, e1, e4⟩ := H hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStableIdeal J → B.IsStableIdeal (pullbackIdeal i A.variety J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStableIdeal s → A.IsStableIdeal J → HasLogCoordinatesAtCenter A.F s w → (B.BoundsIdealAt (pullbackIdeal i A.variety s) (pullbackIdeal i A.variety J) u ↔ A.BoundsIdealAt s J w) :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w hr hgs
  have trB := fun {x y z : IdealSheaf vk B.K} (hx : B.IsStableIdeal x) (hy : B.IsStableIdeal y) (hz : B.IsStableIdeal z) (h1 : B.BoundsIdealAt x y u)
    (h2 : B.BoundsIdealAt y z u) => Cc.see.trans B x y z hx hy hz u hub h1 h2
  have hrad := M.rad.st
  have haG : A.IsStableIdeal M.aG := hrad.2.2.1
  have hbG : A.IsStableIdeal M.bG := hrad.2.2.2.1
  have WS : WallDetectedByIdeal A B i T (ν + 1).factorial M.aG M.bG tp u w :=
    ⟨hwall, trB htp hσ' (stP _ haG) hOut.2.1 e2, trB htp hσ' (stP _ hbG) hOut.2.1 e3⟩
  obtain ⟨hra, -, hrt, hrt'⟩ := hsl.2 u w WS
  have hr_st := hsl.1
  have hgr : HasLogCoordinatesAtCenter A.F r w := hasLogCoordinatesAtCenter_of_boundsIdealAt Cc A hr_st haG hw.1 hra
  refine ⟨WS, ?_, ?_, fun hsI => ?_⟩
  · exact (up r I hr_st hI hgr).1 (trB (stP _ hr_st) htp (stP _ hI) hrt hOut.1)
  · have h1 : A.BoundsIdealAt r M.s₂ w :=
      (up r M.s₂ hr_st M.hs₂ hgr).1 (trB (stP _ hr_st) htp (stP _ M.hs₂) hrt (trB htp hσ' (stP _ M.hs₂) hOut.2.1 e1))
    exact Cc.see.trans A _ _ _ hr_st M.hs₂ M.hs w hw.1 h1 he.2
  · obtain ⟨hT1, hs2σ, hσI⟩ := e4 hsI
    have h1 : B.BoundsIdealAt M.σ' tp u := hOut.2.2 hσI
    have h2 : B.BoundsIdealAt tp (pullbackIdeal i A.variety r) u := hrt' (Or.inl hT1)
    have h3 : B.BoundsIdealAt (pullbackIdeal i A.variety M.s₂) (pullbackIdeal i A.variety r) u :=
      trB (stP _ M.hs₂) hσ' (stP _ hr_st) hs2σ (trB hσ' htp (stP _ hr_st) h1 h2)
    exact Cc.see.trans A _ _ _ M.hs M.hs₂ hr_st w hw.1 he.1 ((up _ _ M.hs₂ hr_st hg2).1 h3)
end
end HasPointwisePrincipalizationSuccOfLower
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
