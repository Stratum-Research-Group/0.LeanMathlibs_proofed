import Desingularization.SemistableReduction.LocalDominatingModels.StableExtensionPrincipal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.RoundFrame
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace PointwiseOrderReductionInduction
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (Cc : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (h4 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundTubeDescription k)
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : Desingularization.LogRegularModels.IdealSheaf k A.K}
include L Fm Cc h4

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_of_isStableExtension (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) {σ σ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hσ : M.c₁.IsStable M.C.X σ)
    (ext : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.IsStableExtension A B i T M.s₂ M.aG M.bG (mulIdeal I (powIdeal M.s M.d)) M.cG (ν + 1) M.C M.c₀ σ σ')
    {u : B.Point} (hCt : u ∈ M.C.tube M.C.X) {J' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space J') z) :
    IsPrincipalAtCenterOnBlowup M.C σ (Desingularization.LogRegularModels.pullback B.space J') u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex hσ.1 hCt
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hR.1
  have hloc := M.round.set.loc
  have LF := Fm.localizationProperties B _ M.C M.c₀ hloc
  have hRB := ((ext.2 u hCt).1 R).1 hR
  have hp := (LF.2.2.2.1 R (L.valuation_point.cen_loc hR.2) ⟨z, hz, hd⟩).2 J'
  obtain ⟨g, hg⟩ := Cc.cn.pr_up hloc.st.1 ext.1.1 (hloc.op.1 hz) hRB.1 hd (hJ z hz)
  exact ⟨R, hR, g, hp.trans hg⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAt_and_isStable_pullback_fst (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) z) ∧ M.c₁.IsStable M.C.X (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) z :=
    RT.2.2.2.2.2.1 a ha.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).1)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 a ha) hP⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAt_and_isStable_pullback_snd (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (ha : A.IsStable a) (hb : A.IsStable b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) z) ∧ M.c₁.IsStable M.C.X (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) z :=
    RT.2.2.2.2.2.1 b hb.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).2)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 b hb) hP⟩

variable (h7 : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.RoundSpacesAgreeAtCommonPoint k)
include h7

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isGoodAtCenter_and_boundsMutually_of_log_sub_le (M0 Ml : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (hcube : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube A B i T N) (hI : A.IsStable I) (ha : A.IsStable a)
    (hb : A.IsStable b) {s10 s1l : Desingularization.LogRegularModels.IdealSheaf k A.K} (h10 : A.IsStable s10) (h1l : A.IsStable s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.space, A.BoundsMutually s1l s10 w → ∃ R, IsCenterOnNormalizedBlowup A.F Ml.s₂ w R ∧ IsCenterOnNormalizedBlowup A.F M0.s₂ w R)
    (erp0 : ∀ u ∈ M0.C.link, M0.roundFrame.ModelBoundsTaylorNorm M0.σ M0.roundFrame.unitIdeal u)
    {τ τ' : Desingularization.LogRegularModels.IdealSheaf k B.K} (hτ : Ml.c₁.IsStable Ml.C.X τ)
    (extτ : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.IsStableExtension A B i T Ml.s₂ Ml.aG Ml.bG (mulIdeal I (powIdeal Ml.s Ml.d)) Ml.cG (ν + 1) Ml.C Ml.c₀ τ τ')
    (agree : ∀ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Desingularization.LogRegularModels.Dominates z (y.map i)) → ∀ u ∈ B.F.tube {z},
      ∀ R, IsCenterOnNormalizedBlowup Ml.C τ u R ↔ IsCenterOnNormalizedBlowup M0.C M0.σ u R)
    {x'' x : ℝ} (hxx : x'' ≤ x)
    (erpl : ∀ u ∈ Ml.C.link, (Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u - Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u ≤ x →
      Ml.roundFrame.ModelBoundsTaylorNorm τ Ml.roundFrame.unitIdeal u ∧ Ml.roundFrame.ModelBoundsTaylorNorm τ (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u ∧ Ml.roundFrame.ModelBoundsTaylorNorm τ (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u) →
      Ml.roundFrame.ModelBoundsTaylorNorm Ml.σ Ml.roundFrame.unitIdeal u ∧
      (Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u - Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u ≤ x'' → Ml.roundFrame.BoundsMutually Ml.σ τ u))
    {w : A.Point} (hw : w ∈ A.F.link)
    (hOl : A.ModelBoundsTaylorNorm Ml.s a w ∧ A.ModelBoundsTaylorNorm Ml.s b w ∧ maxDerivNorm A.F Ml.s I (ν + 1) w = ballSup A.F Ml.s I 1 w)
    (hyp : A.logNorm a w - A.logNorm b w ≤ x → A.BoundsMutually Ml.s M0.s w)
    {u : B.Point} (hub : u ∈ B.F.tube B.space) (hr : IsRestriction i u w) (hv : u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A Ml.s₂ I (ν + 1) w) :
    IsLogRegularAtCenterOnBlowup Ml.C Ml.σ u ∧ (A.logNorm a w - A.logNorm b w ≤ x'' →
      (A.ModelBoundsTaylorNorm M0.s a w ∧ A.ModelBoundsTaylorNorm M0.s b w ∧ maxDerivNorm A.F M0.s I (ν + 1) w = ballSup A.F M0.s I 1 w) ∧
      u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M0.s₂ I (ν + 1) w ∧ IsLogRegularAtCenterOnBlowup M0.C M0.σ u ∧ B.BoundsMutually Ml.σ' M0.σ' u) := by
  have CF := Fm.cubeProperties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ Ml.C Ml.c₀ Ml.c₁ Ml.round
  have seeOne : ∀ (M : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.CubeRoundData A B i T N ν I a b) (σ : Desingularization.LogRegularModels.IdealSheaf k B.K), M.c₁.IsStable M.C.X σ → u ∈ M.C.tube M.C.X →
      (M.roundFrame.ModelBoundsTaylorNorm σ M.roundFrame.unitIdeal u ↔ IsLogRegularAtCenterOnBlowup M.C σ u) := fun M σ hσ hu =>
    (Cc.see.ops M.roundFrame σ M.roundFrame.unitIdeal M.roundFrame.unitIdeal hσ.1 (Cc.see.st M.roundFrame).1.1 (Cc.see.st M.roundFrame).1.1 u hu).2.2.2.1
  obtain ⟨-, hCtl, hCLl, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_link_and_isOverWall_of_isRestriction L Fm Cc h4 Ml hcube hI ha hb hw hOl hub hr hv
  obtain ⟨w', -, hr', -, hJ, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have nA : Desingularization.LogRegularModels.idealNorm Ml.C.X (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u = A.idealNorm a w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 a ha).1 u hCtl).trans (hJ a ha.1.1)
  have nB : Desingularization.LogRegularModels.idealNorm Ml.C.X (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u = A.idealNorm b w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 b hb).1 u hCtl).trans (hJ b hb.1.1)
  have psi : Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u - Ml.roundFrame.logNorm (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u = A.logNorm a w' - A.logNorm b w' := by
    show Real.log (Desingularization.LogRegularModels.idealNorm Ml.C.X _ u) - Real.log (Desingularization.LogRegularModels.idealNorm Ml.C.X _ u) = _
    rw [nA, nB]
  obtain ⟨hPa, hSa⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAt_and_isStable_pullback_fst L Fm Cc h4 Ml hcube ha hb
  obtain ⟨hPb, hSb⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAt_and_isStable_pullback_snd L Fm Cc h4 Ml hcube ha hb
  have key : A.logNorm a w' - A.logNorm b w' ≤ x →
      (A.ModelBoundsTaylorNorm M0.s a w' ∧ A.ModelBoundsTaylorNorm M0.s b w' ∧ maxDerivNorm A.F M0.s I (ν + 1) w' = ballSup A.F M0.s I 1 w') ∧
      u.v T = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.gammaRadius A M0.s₂ I (ν + 1) w' ∧ IsLogRegularAtCenterOnBlowup M0.C M0.σ u ∧ IsLogRegularAtCenterOnBlowup Ml.C τ u ∧ IsLogRegularAtCenterOnBlowup B.F τ' u ∧
      (∀ R, IsCenterOnNormalizedBlowup B.F τ' u R ↔ IsCenterOnNormalizedBlowup B.F M0.σ' u R) ∧
      Ml.roundFrame.ModelBoundsTaylorNorm τ (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space a)) u ∧ Ml.roundFrame.ModelBoundsTaylorNorm τ (Desingularization.LogRegularModels.pullback B.space (pullAlong i A.space b)) u := by
    intro hle
    obtain ⟨hO0, hgam, hz⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.gammaRadius_eq_and_exists_common_of_boundsMutually L Fm Cc h4 h7 M0 Ml hcube hI ha hb h10 h1l l0 ll star hw hOl (hyp hle)
    have hv0 := hv.trans hgam.symm
    obtain ⟨-, hCt0, hCL0, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.mem_link_and_isOverWall_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr hv0
    have hg0 : IsLogRegularAtCenterOnBlowup M0.C M0.σ u := (seeOne M0 M0.σ M0.hσ hCt0).1 (erp0 u hCL0)
    obtain ⟨z, hzX, hzy, hzt⟩ := hz u hub hr hv
    have cτ := agree z hzX hzy u hzt
    have E0 := M0.ext.2 u hCt0
    have Eτ := extτ.2 u hCtl
    have cB : ∀ R, IsCenterOnNormalizedBlowup B.F τ' u R ↔ IsCenterOnNormalizedBlowup B.F M0.σ' u R := fun R => ((Eτ.1 R).symm.trans (cτ R)).trans (E0.1 R)
    have gτ' : IsLogRegularAtCenterOnBlowup B.F τ' u := (isGoodAtCenter_congr cB).2 (E0.2.1.1 hg0)
    have gτ : IsLogRegularAtCenterOnBlowup Ml.C τ u := Eτ.2.1.2 gτ'
    exact ⟨hO0, hv0, hg0, gτ, gτ', cB,
      Cc.cn.pr_see Ml.round.pp hτ.1 hSa.1 hCtl gτ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_of_isStableExtension L Fm Cc h4 Ml hτ extτ hCtl hPa),
      Cc.cn.pr_see Ml.round.pp hτ.1 hSb.1 hCtl gτ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isPrincipalAtCenter_of_isStableExtension L Fm Cc h4 Ml hτ extτ hCtl hPb)⟩
  have hgl : IsLogRegularAtCenterOnBlowup Ml.C Ml.σ u := by
    by_cases hle : A.logNorm a w' - A.logNorm b w' ≤ x
    · obtain ⟨-, -, -, gτ, -, -, pa, pb⟩ := key hle
      exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).1
    · exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun h => absurd (by rw [← psi]; exact h) hle)).1
  refine ⟨hgl, fun hle => ?_⟩
  obtain ⟨hO0, hv0, hg0, gτ, gτ', cB, pa, pb⟩ := key (hle.trans hxx)
  have hq := (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).2 (by rw [psi]; exact hle)
  have El := Ml.ext.2 u hCtl
  have Eτ := extτ.2 u hCtl
  have e1 : B.BoundsMutually Ml.σ' τ' u := El.2.2.1 τ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.isStable_of_appendsBallFamily Ml.round.app hτ) hq τ' extτ.1 Eτ.1
  have e2 : B.BoundsMutually τ' M0.σ' u := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_of_isModelCenter_iff Cc B extτ.1 M0.ext.1 hub cB gτ'
  exact ⟨hO0, hv0, hg0, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction.boundsMutually_trans Cc B Ml.ext.1 extτ.1 M0.ext.1 hub e1 e2⟩
end
end PointwiseOrderReductionInduction
end Desingularization.SemistableReduction.Cubes
