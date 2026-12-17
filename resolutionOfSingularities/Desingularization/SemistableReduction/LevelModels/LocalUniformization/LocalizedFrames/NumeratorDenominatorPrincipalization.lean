import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CommonCenter
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace HasPointwisePrincipalizationSuccOfLower
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk)
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf vk A.K}
include L Fm Cc h4

theorem isPrincipalAtCenter_pullback_of_isPrincipalAt (M : RoundData A B i T N ν I a b) {σ σ' : IdealSheaf vk B.K} (hσ : M.c₁.IsStableIdeal M.C.X σ)
    (ext : ExtendsStableIdeal A B i T M.s₂ M.aG M.bG (idealMul I (idealPow M.s M.d)) M.cG (ν + 1) M.C M.c₀ σ σ')
    {u : B.Point} (hCt : u ∈ M.C.tube M.C.X) {J' : IdealSheaf vk B.K} (hJ : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety J') z) :
    IsPrincipalAtCenter M.C σ (pullback B.variety J') u := by
  obtain ⟨R, hR, -⟩ := Cc.cn.ex hσ.1 hCt
  obtain ⟨z, hz, -, -, -, -, -, -, hd⟩ := hR.1
  have hloc := M.round.set.loc
  have LF := Fm.localization_properties B _ M.C M.c₀ hloc
  have hRB := ((ext.2 u hCt).1 R).1 hR
  have hp := (LF.2.2.2.1 R (L.valuation_point.cen_loc hR.2) ⟨z, hz, hd⟩).2 J'
  obtain ⟨g, hg⟩ := Cc.cn.pr_up hloc.st.1 ext.1.1 (hloc.op.1 hz) hRB.1 hd (hJ z hz)
  exact ⟨R, hR, g, hp.trans hg⟩

theorem isPrincipalAt_and_isStableIdeal_pullback_numerator (M : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a)) z) ∧ M.c₁.IsStableIdeal M.C.X (pullback B.variety (pullbackIdeal i A.variety a)) := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety a)) z :=
    RT.2.2.2.2.2.1 a ha.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).1)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 a ha) hP⟩

theorem isPrincipalAt_and_isStableIdeal_pullback_denominator (M : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) :
    (∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety b)) z) ∧ M.c₁.IsStableIdeal M.C.X (pullback B.variety (pullbackIdeal i A.variety b)) := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N M.s₂ M.V _ M.aG M.bG M.cG _ _ M.C M.c₀ M.c₁ M.round
  have hP : ∀ z ∈ M.C.X, IsPrincipalAt (pullback B.variety (pullbackIdeal i A.variety b)) z :=
    RT.2.2.2.2.2.1 b hb.1 (fun y hy => ((Cc.cn.pr_mul M.hs₂.1 ha.1 hb.1 (M.rad.op.1 hy)).1 (M.prV y hy).1).2)
  exact ⟨hP, RT.2.2.2.1 _ (CF.2.2.2.1 b hb) hP⟩

variable (h7 : WallBlowupIndependentOfRadius vk)
include h7

theorem hasLogCoordinatesAtCenter_and_equivalentAt_of_lg_le (M0 Ml : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (hI : A.IsStableIdeal I) (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) {s10 s1l : IdealSheaf vk A.K} (h10 : A.IsStableIdeal s10) (h1l : A.IsStableIdeal s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.variety, A.EquivalentAt s1l s10 w → ∃ R, IsCenterOnModel A.F Ml.s₂ w R ∧ IsCenterOnModel A.F M0.s₂ w R)
    (erp0 : ∀ u ∈ M0.C.normalizedTube, M0.roundFrame.BoundsIdealAt M0.σ M0.roundFrame.unitIdeal u)
    {τ τ' : IdealSheaf vk B.K} (hτ : Ml.c₁.IsStableIdeal Ml.C.X τ)
    (extτ : ExtendsStableIdeal A B i T Ml.s₂ Ml.aG Ml.bG (idealMul I (idealPow Ml.s Ml.d)) Ml.cG (ν + 1) Ml.C Ml.c₀ τ τ')
    (agree : ∀ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Dominates z (y.map (i.restrictScalars vk.integer))) → ∀ u ∈ B.F.tube {z},
      ∀ R, IsCenterOnModel Ml.C τ u R ↔ IsCenterOnModel M0.C M0.σ u R)
    {x'' x : ℝ} (hxx : x'' ≤ x)
    (erpl : ∀ u ∈ Ml.C.normalizedTube, (Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety a)) u - Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety b)) u ≤ x →
      Ml.roundFrame.BoundsIdealAt τ Ml.roundFrame.unitIdeal u ∧ Ml.roundFrame.BoundsIdealAt τ (pullback B.variety (pullbackIdeal i A.variety a)) u ∧ Ml.roundFrame.BoundsIdealAt τ (pullback B.variety (pullbackIdeal i A.variety b)) u) →
      Ml.roundFrame.BoundsIdealAt Ml.σ Ml.roundFrame.unitIdeal u ∧
      (Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety a)) u - Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety b)) u ≤ x'' → Ml.roundFrame.EquivalentAt Ml.σ τ u))
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hOl : A.BoundsIdealAt Ml.s a w ∧ A.BoundsIdealAt Ml.s b w ∧ maxTaylorCoeffNorm A.F Ml.s I (ν + 1) w = supNormOnBall A.F Ml.s I 1 w)
    (hyp : A.logNorm a w - A.logNorm b w ≤ x → A.EquivalentAt Ml.s M0.s w)
    {u : B.Point} (hub : u ∈ B.F.tube B.variety) (hr : IsRestriction i u w) (hv : u.v T = gammaRadius A Ml.s₂ I (ν + 1) w) :
    HasLogCoordinatesAtCenter Ml.C Ml.σ u ∧ (A.logNorm a w - A.logNorm b w ≤ x'' →
      (A.BoundsIdealAt M0.s a w ∧ A.BoundsIdealAt M0.s b w ∧ maxTaylorCoeffNorm A.F M0.s I (ν + 1) w = supNormOnBall A.F M0.s I 1 w) ∧
      u.v T = gammaRadius A M0.s₂ I (ν + 1) w ∧ HasLogCoordinatesAtCenter M0.C M0.σ u ∧ B.EquivalentAt Ml.σ' M0.σ' u) := by
  have CF := Fm.cube_properties A B i Unit (fun _ => T) (fun _ => N) hcube
  have RT := h4 A B i T N Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ Ml.C Ml.c₀ Ml.c₁ Ml.round
  have seeOne : ∀ (M : RoundData A B i T N ν I a b) (σ : IdealSheaf vk B.K), M.c₁.IsStableIdeal M.C.X σ → u ∈ M.C.tube M.C.X →
      (M.roundFrame.BoundsIdealAt σ M.roundFrame.unitIdeal u ↔ HasLogCoordinatesAtCenter M.C σ u) := fun M σ hσ hu =>
    (Cc.see.ops M.roundFrame σ M.roundFrame.unitIdeal M.roundFrame.unitIdeal hσ.1 (Cc.see.st M.roundFrame).1.1 (Cc.see.st M.roundFrame).1.1 u hu).2.2.2.1
  obtain ⟨-, hCtl, hCLl, -, -⟩ := mem_normalizedTube_and_wall_of_isRestriction L Fm Cc h4 Ml hcube hI ha hb hw hOl hub hr hv
  obtain ⟨w', -, hr', -, hJ, -⟩ := CF.2.2.2.2.2.2.1 u hub
  obtain rfl := isRestriction_unique hr' hr
  have nA : idealNorm Ml.C.X (pullback B.variety (pullbackIdeal i A.variety a)) u = A.idealNorm a w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 a ha).1 u hCtl).trans (hJ a ha.1.1)
  have nB : idealNorm Ml.C.X (pullback B.variety (pullbackIdeal i A.variety b)) u = A.idealNorm b w' :=
    (RT.2.2.2.2.1 _ (CF.2.2.2.1 b hb).1 u hCtl).trans (hJ b hb.1.1)
  have psi : Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety a)) u - Ml.roundFrame.logNorm (pullback B.variety (pullbackIdeal i A.variety b)) u = A.logNorm a w' - A.logNorm b w' := by
    show Real.log (idealNorm Ml.C.X _ u) - Real.log (idealNorm Ml.C.X _ u) = _
    rw [nA, nB]
  obtain ⟨hPa, hSa⟩ := isPrincipalAt_and_isStableIdeal_pullback_numerator L Fm Cc h4 Ml hcube ha hb
  obtain ⟨hPb, hSb⟩ := isPrincipalAt_and_isStableIdeal_pullback_denominator L Fm Cc h4 Ml hcube ha hb
  have key : A.logNorm a w' - A.logNorm b w' ≤ x →
      (A.BoundsIdealAt M0.s a w' ∧ A.BoundsIdealAt M0.s b w' ∧ maxTaylorCoeffNorm A.F M0.s I (ν + 1) w' = supNormOnBall A.F M0.s I 1 w') ∧
      u.v T = gammaRadius A M0.s₂ I (ν + 1) w' ∧ HasLogCoordinatesAtCenter M0.C M0.σ u ∧ HasLogCoordinatesAtCenter Ml.C τ u ∧ HasLogCoordinatesAtCenter B.F τ' u ∧
      (∀ R, IsCenterOnModel B.F τ' u R ↔ IsCenterOnModel B.F M0.σ' u R) ∧
      Ml.roundFrame.BoundsIdealAt τ (pullback B.variety (pullbackIdeal i A.variety a)) u ∧ Ml.roundFrame.BoundsIdealAt τ (pullback B.variety (pullbackIdeal i A.variety b)) u := by
    intro hle
    obtain ⟨hO0, hgam, hz⟩ := exists_common_center_of_equivalentAt L Fm Cc h4 h7 M0 Ml hcube hI ha hb h10 h1l l0 ll star hw hOl (hyp hle)
    have hv0 := hv.trans hgam.symm
    obtain ⟨-, hCt0, hCL0, -⟩ := mem_normalizedTube_and_wall_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr hv0
    have hg0 : HasLogCoordinatesAtCenter M0.C M0.σ u := (seeOne M0 M0.σ M0.hσ hCt0).1 (erp0 u hCL0)
    obtain ⟨z, hzX, hzy, hzt⟩ := hz u hub hr hv
    have cτ := agree z hzX hzy u hzt
    have E0 := M0.ext.2 u hCt0
    have Eτ := extτ.2 u hCtl
    have cB : ∀ R, IsCenterOnModel B.F τ' u R ↔ IsCenterOnModel B.F M0.σ' u R := fun R => ((Eτ.1 R).symm.trans (cτ R)).trans (E0.1 R)
    have gτ' : HasLogCoordinatesAtCenter B.F τ' u := (hasLogCoordinatesAtCenter_congr cB).2 (E0.2.1.1 hg0)
    have gτ : HasLogCoordinatesAtCenter Ml.C τ u := Eτ.2.1.2 gτ'
    exact ⟨hO0, hv0, hg0, gτ, gτ', cB,
      Cc.cn.pr_see Ml.round.pp hτ.1 hSa.1 hCtl gτ (isPrincipalAtCenter_pullback_of_isPrincipalAt L Fm Cc h4 Ml hτ extτ hCtl hPa),
      Cc.cn.pr_see Ml.round.pp hτ.1 hSb.1 hCtl gτ (isPrincipalAtCenter_pullback_of_isPrincipalAt L Fm Cc h4 Ml hτ extτ hCtl hPb)⟩
  have hgl : HasLogCoordinatesAtCenter Ml.C Ml.σ u := by
    by_cases hle : A.logNorm a w' - A.logNorm b w' ≤ x
    · obtain ⟨-, -, -, gτ, -, -, pa, pb⟩ := key hle
      exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).1
    · exact (seeOne Ml Ml.σ Ml.hσ hCtl).1 (erpl u hCLl (fun h => absurd (by rw [← psi]; exact h) hle)).1
  refine ⟨hgl, fun hle => ?_⟩
  obtain ⟨hO0, hv0, hg0, gτ, gτ', cB, pa, pb⟩ := key (hle.trans hxx)
  have hq := (erpl u hCLl (fun _ => ⟨(seeOne Ml τ hτ hCtl).2 gτ, pa, pb⟩)).2 (by rw [psi]; exact hle)
  have El := Ml.ext.2 u hCtl
  have Eτ := extτ.2 u hCtl
  have e1 : B.EquivalentAt Ml.σ' τ' u := El.2.2.1 τ (isStableIdeal_of_appendsBallFamily Ml.round.app hτ) hq τ' extτ.1 Eτ.1
  have e2 : B.EquivalentAt τ' M0.σ' u := equivalentAt_of_isCenterOnModel_iff Cc B extτ.1 M0.ext.1 hub cB gτ'
  exact ⟨hO0, hv0, hg0, equivalentAt_trans Cc B Ml.ext.1 extτ.1 M0.ext.1 hub e1 e2⟩
end
end HasPointwisePrincipalizationSuccOfLower
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
