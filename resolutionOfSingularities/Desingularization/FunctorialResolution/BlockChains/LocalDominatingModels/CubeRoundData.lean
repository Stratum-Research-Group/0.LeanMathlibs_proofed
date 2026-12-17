import Desingularization.SemistableReduction.LocalDominatingModels.CubeRoundData
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.IdealNormBounds
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace PointwiseOrderReductionInduction
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.IsStableExtension (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (s a b H c : Desingularization.LogRegularModels.IdealSheaf k A.K) (e : ℕ) (C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j)
    (c₀ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X) (σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K) : Prop :=
  B.IsStable σ' ∧ ∀ u ∈ C.tube C.X, (∀ R, IsCenterOnNormalizedBlowup C σ u R ↔ IsCenterOnNormalizedBlowup B.F σ' u R) ∧
    (IsLogRegularAtCenterOnBlowup C σ u ↔ IsLogRegularAtCenterOnBlowup B.F σ' u) ∧ (∀ σ₂, c₀.IsStable C.X σ₂ → BoundsMutually C σ σ₂ u → ∀ σ₂', B.IsStable σ₂' →
      (∀ R, IsCenterOnNormalizedBlowup C σ₂ u R ↔ IsCenterOnNormalizedBlowup B.F σ₂' u R) → B.BoundsMutually σ' σ₂' u) ∧
    (IsLogRegularAtCenterOnBlowup C σ u → B.ModelBoundsTaylorNorm σ' (pullAlong i A.space s) u ∧ B.ModelBoundsTaylorNorm σ' (pullAlong i A.space a) u ∧ B.ModelBoundsTaylorNorm σ' (pullAlong i A.space b) u ∧
      (u.v T = 1 → B.ModelBoundsTaylorNorm (pullAlong i A.space s) σ' u) ∧
      ∀ w, IsRestriction i u w → ∀ n < e, maxDerivNorm A.F s H n w * u.v T ^ n = A.idealNorm c w * u.v T ^ e →
        maxDerivNorm B.F σ' (pullAlong i A.space H) (e - 1) u = ballSup B.F σ' (pullAlong i A.space H) 1 u)

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData (A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (i : A.K →ₐ[k] B.K) (T : B.K) (N ν : ℕ) (I a b : Desingularization.LogRegularModels.IdealSheaf k A.K) where
  s : Desingularization.LogRegularModels.IdealSheaf k A.K
  s₂ : Desingularization.LogRegularModels.IdealSheaf k A.K
  aG : Desingularization.LogRegularModels.IdealSheaf k A.K
  bG : Desingularization.LogRegularModels.IdealSheaf k A.K
  cG : Desingularization.LogRegularModels.IdealSheaf k A.K
  d : ℕ
  V : Desingularization.LogRegularModels.Model k A.K
  C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j
  c₀ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X
  c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X
  σ : Desingularization.LogRegularModels.IdealSheaf k B.K
  σ' : Desingularization.LogRegularModels.IdealSheaf k B.K
  hs : A.IsStable s
  hs₂ : A.IsStable s₂
  lref : IsLogRefinement A.F s s₂
  rad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction A s₂ V (mulIdeal I (powIdeal s d)) aG bG cG (ν + 1).factorial (ν + 1)
  prV : ∀ y ∈ V, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (mulIdeal a b)) y ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space bG) y ∧ IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space cG) y ∧
    IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space s) y
  tubeV : ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm s (mulIdeal a b) w → maxDerivNorm A.F s I (ν + 1) w = ballSup A.F s I 1 w → w ∈ A.F.tube V
  gam : ∀ w ∈ A.F.tube V, 0 < _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w ∧
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w ^ (ν + 1).factorial * A.idealNorm bG w = A.idealNorm aG w ∧
    (A.ModelBoundsTaylorNorm s₂ I w → _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w = 1) ∧
    ∃ n < ν + 1, maxDerivNorm A.F s₂ (mulIdeal I (powIdeal s d)) n w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w ^ n =
      A.idealNorm cG w * _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w ^ (ν + 1)
  hN : ∀ w ∈ A.F.link, w ∈ A.F.tube V → Real.exp (-1) ^ N ≤ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A s₂ I (ν + 1) w
  round : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction A B i T N s₂ V (mulIdeal I (powIdeal s d)) aG bG cG (ν + 1).factorial (ν + 1) C c₀ c₁
  hσ : c₁.IsStable C.X σ
  ext : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.IsStableExtension A B i T s₂ aG bG (mulIdeal I (powIdeal s d)) cG (ν + 1) C c₀ σ σ'

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
include L Fm Cc h4

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_tube_openSet_and_isGoodAtCenter (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b) {w : A.Point} (hw : w ∈ A.F.link)
    (hO : A.ModelBoundsTaylorNorm M.s a w ∧ A.ModelBoundsTaylorNorm M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w) :
    w ∈ A.F.tube M.V ∧ IsLogRegularAtCenterOnBlowup A.F M.s w ∧ IsLogRegularAtCenterOnBlowup A.F M.s₂ w ∧ A.BoundsMutually M.s M.s₂ w ∧ A.ModelBoundsTaylorNorm M.s₂ a w ∧ A.ModelBoundsTaylorNorm M.s₂ b w ∧
      (A.ModelBoundsTaylorNorm M.s I w → A.ModelBoundsTaylorNorm M.s₂ I w) := by
  have hwt := hw.1
  have hab : A.ModelBoundsTaylorNorm M.s (mulIdeal a b) w := ((Cc.see.ops A M.s a b M.hs.1 ha.1 hb.1 w hwt).1).2 ⟨hO.1, hO.2.1⟩
  have hV := M.tubeV w hwt hab hO.2.2
  have hg : IsLogRegularAtCenterOnBlowup A.F M.s w := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isGoodAtCenter_of_modelBoundsTaylorNorm Cc A M.hs ha hwt hO.1
  obtain ⟨he, hg2⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_and_isGoodAtCenter_of_isLogRefinement Cc A M.hs M.hs₂ M.lref hwt hg
  exact ⟨hV, hg, hg2, he, Cc.see.trans A _ _ _ M.hs₂ M.hs ha w hwt he.2 hO.1,
    Cc.see.trans A _ _ _ M.hs₂ M.hs hb w hwt he.2 hO.2.1,
    fun h => Cc.see.trans A _ _ _ M.hs₂ M.hs hI w hwt he.2 h⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.exists_isRestriction_toFun_eq_gammaRadius (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) {w : A.Point} (hw : w ∈ A.F.link)
    (hV : w ∈ A.F.tube M.V) :
    ∃ u ∈ B.F.tube B.space, IsRestriction i u w ∧ u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M.s₂ I (ν + 1) w := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨g0, geq, -, -⟩ := M.gam w hV
  have g1 := (M.rad.num w hV _ g0.le geq).1
  have e : A.idealNorm A.F.π w = Real.exp (-1) := hw.2
  obtain ⟨u, hu, hr, hv⟩ := CF.2.2.2.2.2.2.2.1 w hw.1 (fun _ => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M.s₂ I (ν + 1) w)
    (fun _ => ⟨by rw [e]; exact M.hN w hw hV, g1⟩)
  exact ⟨u, hu, hr, hv ()⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_refinedTargetIdeal (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) {u : B.Point} (hu : u ∈ M.C.tube M.C.X) (hub : u ∈ B.F.tube B.space)
    {J' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J') z) : IsPrincipalAtCenterOnBlowup B.F M.σ' J' u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex M.ext.1.1 hub
  have hRC := ((M.ext.2 u hu).1 R).2 hR
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hRC.1
  have hloc := M.round.set.loc
  exact ⟨R, hR, Cc.cn.pr_up hloc.st.1 M.ext.1.1 (hloc.op.1 hz) hR.1 hd (hJ z hz)⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_link_and_isOverWall_of_isRestriction (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b)
    {w : A.Point} (hw : w ∈ A.F.link)
    (hO : A.ModelBoundsTaylorNorm M.s a w ∧ A.ModelBoundsTaylorNorm M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M.s₂ I (ν + 1) w) :
    u ∈ B.F.link ∧ u ∈ M.C.tube M.C.X ∧ u ∈ M.C.link ∧
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWall A B i T (ν + 1).factorial M.aG M.bG u w ∧
    (IsLogRegularAtCenterOnBlowup M.C M.σ u → IsLogRegularAtCenterOnBlowup B.F M.σ' u ∧ B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space a) u ∧ B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space b) u ∧
      maxDerivNorm B.F M.σ' (pullAlong i A.space I) ν u = ballSup B.F M.σ' (pullAlong i A.space I) 1 u ∧
      B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space M.aG) u ∧ B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space M.bG) u ∧ B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space M.s₂) u ∧
      (A.ModelBoundsTaylorNorm M.s I w → u.v T = 1 ∧ B.ModelBoundsTaylorNorm (pullAlong i A.space M.s₂) M.σ' u ∧ B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space I) u)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_tube_openSet_and_isGoodAtCenter L Fm Cc h4 M hI ha hb hw hO
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  obtain ⟨g0, geq, g1, ⟨n0, hn0, hn0e⟩⟩ := M.gam w hV
  obtain ⟨w', -, hr', hπ, -, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have hBL : u ∈ B.F.link := ⟨hub, hπ.trans hw.2⟩
  have hwall : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWall A B i T (ν + 1).factorial M.aG M.bG u w' := ⟨hub, hw.1, hr, by rw [hv]; exact geq⟩
  have hCt : u ∈ M.C.tube M.C.X := (RT.2.2.1 u).2 ⟨w', hV, hwall⟩
  have hCL : u ∈ M.C.link := by rw [RT.2.1]; exact ⟨hBL, hCt⟩
  refine ⟨hBL, hCt, hCL, hwall, fun hgd => ?_⟩
  have E := M.ext.2 u hCt
  have hgd' : IsLogRegularAtCenterOnBlowup B.F M.σ' u := E.2.1.1 hgd
  obtain ⟨e1, e2, e3, e4, e5⟩ := E.2.2.2 hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStable J → B.IsStable (pullAlong i A.space J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStable s → A.IsStable J → IsLogRegularAtCenterOnBlowup A.F s w' → (B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space J) u ↔ A.ModelBoundsTaylorNorm s J w') :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w' hr hgs
  have tr : ∀ J, A.IsStable J → A.ModelBoundsTaylorNorm M.s₂ J w' → B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space J) u := fun J hJ h =>
    Cc.see.trans B _ _ _ hσ' (stP _ M.hs₂) (stP _ hJ) u hub e1 ((up _ _ M.hs₂ hJ hg2).2 h)
  have hord := e5 w' hr n0 hn0 (by rw [hv]; exact hn0e)
  simp only [Nat.add_sub_cancel] at hord
  set G := powIdeal M.s M.d with hG
  have hGst : A.IsStable G := ((Cc.see.st A).2.2 _ _ M.hs M.hs).2.2 M.d
  have hpull := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.pullback_pullAlong_mulIdeal L A B i I G
  have dn_eq : ∀ n, maxDerivNorm B.F M.σ' (pullAlong i A.space (mulIdeal I G)) n u = maxDerivNorm B.F M.σ' (mulIdeal (pullAlong i A.space I) (pullAlong i A.space G)) n u :=
    fun n => by unfold maxDerivNorm; rw [hpull]
  have bs_eq : ∀ r, ballSup B.F M.σ' (pullAlong i A.space (mulIdeal I G)) r u = ballSup B.F M.σ' (mulIdeal (pullAlong i A.space I) (pullAlong i A.space G)) r u :=
    fun r => by unfold ballSup; rw [hpull]
  rw [dn_eq, bs_eq] at hord
  have hprG : IsPrincipalAtCenterOnBlowup B.F M.σ' (pullAlong i A.space G) u := by
    refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_refinedTargetIdeal L Fm Cc h4 M hCt hub (RT.2.2.2.2.2.1 G hGst.1 fun y hy => ?_)
    exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAt_pullback_powIdeal Cc A M.hs M.hs₂ (M.rad.op.1 hy) (M.prV y hy).2.2.2 M.d
  have DN := Cc.num B.K B.j B.F M.σ' (pullAlong i A.space I) hσ'.1 (stP _ hI).1 u hub
  have DG := Cc.num B.K B.j B.F M.σ' (pullAlong i A.space G) hσ'.1 (stP _ hGst).1 u hub
  have gpos : 0 < Desingularization.LogRegularModels.idealNorm B.F.X (pullAlong i A.space G) u := (DG.2 hgd').2.1
  have hmul := (DN.2 hgd').2.2.2.2.2.2.2.2.2 (pullAlong i A.space G) B.pp (stP _ hGst).1 hprG
  rw [hmul.1, hmul.2 1 zero_le_one le_rfl] at hord
  have hordI := mul_right_cancel₀ gpos.ne' hord
  refine ⟨hgd', tr a ha hs2a, tr b hb hs2b, hordI, e2, e3, e1, fun hsI => ?_⟩
  have hI2 := hs2I hsI
  have hT1 : u.v T = 1 := by rw [hv]; exact g1 hI2
  exact ⟨hT1, e4 hT1, tr I hI hI2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isOverWallDominatingIdeals_of_isSlice (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hI : A.IsStable I) (ha : A.IsStable a) (hb : A.IsStable b)
    {w : A.Point} (hw : w ∈ A.F.link)
    (hO : A.ModelBoundsTaylorNorm M.s a w ∧ A.ModelBoundsTaylorNorm M.s b w ∧ maxDerivNorm A.F M.s I (ν + 1) w = ballSup A.F M.s I 1 w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M.s₂ I (ν + 1) w)
    (hgd : IsLogRegularAtCenterOnBlowup M.C M.σ u) {tp : Desingularization.LogRegularModels.IdealSheaf k B.K} (htp : B.IsStable tp)
    (hOut : B.ModelBoundsTaylorNorm tp (pullAlong i A.space I) u ∧ B.ModelBoundsTaylorNorm tp M.σ' u ∧ (B.ModelBoundsTaylorNorm M.σ' (pullAlong i A.space I) u → B.ModelBoundsTaylorNorm M.σ' tp u))
    {r : Desingularization.LogRegularModels.IdealSheaf k A.K} (hsl : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsSlice A B i T (ν + 1).factorial M.aG M.bG tp r) :
    _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i T (ν + 1).factorial M.aG M.bG tp u w ∧
    (A.ModelBoundsTaylorNorm r I w ∧ A.ModelBoundsTaylorNorm r M.s w ∧ (A.ModelBoundsTaylorNorm M.s I w → A.ModelBoundsTaylorNorm M.s r w)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  obtain ⟨hV, hg, hg2, he, hs2a, hs2b, hs2I⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_tube_openSet_and_isGoodAtCenter L Fm Cc h4 M hI ha hb hw hO
  obtain ⟨-, -, -, hwall, H⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_link_and_isOverWall_of_isRestriction L Fm Cc h4 M hcube hI ha hb hw hO hub hr hv
  obtain ⟨hgd', -, -, -, e2, e3, e1, e4⟩ := H hgd
  have hσ' := M.ext.1
  have stP : ∀ J, A.IsStable J → B.IsStable (pullAlong i A.space J) := CF.2.2.2.1
  have up : ∀ s J, A.IsStable s → A.IsStable J → IsLogRegularAtCenterOnBlowup A.F s w → (B.ModelBoundsTaylorNorm (pullAlong i A.space s) (pullAlong i A.space J) u ↔ A.ModelBoundsTaylorNorm s J w) :=
    fun s J hs hJ hgs => Cc.see.up A B i Unit (fun _ => T) (fun _ => N) hcube s J hs.1 hJ.1 u hub w hr hgs
  have trB := fun {x y z : Desingularization.LogRegularModels.IdealSheaf k B.K} (hx : B.IsStable x) (hy : B.IsStable y) (hz : B.IsStable z) (h1 : B.ModelBoundsTaylorNorm x y u)
    (h2 : B.ModelBoundsTaylorNorm y z u) => Cc.see.trans B x y z hx hy hz u hub h1 h2
  have hrad := M.rad.st
  have haG : A.IsStable M.aG := hrad.2.2.1
  have hbG : A.IsStable M.bG := hrad.2.2.2.1
  have WS : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOverWallDominatingIdeals A B i T (ν + 1).factorial M.aG M.bG tp u w :=
    ⟨hwall, trB htp hσ' (stP _ haG) hOut.2.1 e2, trB htp hσ' (stP _ hbG) hOut.2.1 e3⟩
  obtain ⟨hra, -, hrt, hrt'⟩ := hsl.2 u w WS
  have hr_st := hsl.1
  have hgr : IsLogRegularAtCenterOnBlowup A.F r w := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isGoodAtCenter_of_modelBoundsTaylorNorm Cc A hr_st haG hw.1 hra
  refine ⟨WS, ?_, ?_, fun hsI => ?_⟩
  · exact (up r I hr_st hI hgr).1 (trB (stP _ hr_st) htp (stP _ hI) hrt hOut.1)
  · have h1 : A.ModelBoundsTaylorNorm r M.s₂ w :=
      (up r M.s₂ hr_st M.hs₂ hgr).1 (trB (stP _ hr_st) htp (stP _ M.hs₂) hrt (trB htp hσ' (stP _ M.hs₂) hOut.2.1 e1))
    exact Cc.see.trans A _ _ _ hr_st M.hs₂ M.hs w hw.1 h1 he.2
  · obtain ⟨hT1, hs2σ, hσI⟩ := e4 hsI
    have h1 : B.ModelBoundsTaylorNorm M.σ' tp u := hOut.2.2 hσI
    have h2 : B.ModelBoundsTaylorNorm tp (pullAlong i A.space r) u := hrt' (Or.inl hT1)
    have h3 : B.ModelBoundsTaylorNorm (pullAlong i A.space M.s₂) (pullAlong i A.space r) u :=
      trB (stP _ M.hs₂) hσ' (stP _ hr_st) hs2σ (trB hσ' htp (stP _ hr_st) h1 h2)
    exact Cc.see.trans A _ _ _ M.hs M.hs₂ hr_st w hw.1 he.1 ((up _ _ M.hs₂ hr_st hg2).1 h3)
end
end PointwiseOrderReductionInduction
end Desingularization.SemistableReduction.Cubes
