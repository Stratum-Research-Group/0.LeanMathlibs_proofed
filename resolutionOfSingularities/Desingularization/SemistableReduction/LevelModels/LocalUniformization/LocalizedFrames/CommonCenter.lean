import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.StableIdealExtension
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.MonomialSubmodule
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace HasPointwisePrincipalizationSuccOfLower
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem mem_tube_variety_of_subset_normalizedBlowup {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j} {s : IdealSheaf vk K} {V : ModelSpace vk K}
    (hV : V ⊆ normalizedBlowup F.X s) {w : GlobalPrincipalization.SeminormPoint vk K} (hw : w ∈ F.tube V) : w ∈ F.tube F.X := by
  obtain ⟨h1, h2, R, hR, hc⟩ := hw
  obtain ⟨R0, hR0, -, -, -, -, -, -, hd⟩ := hV hR
  exact ⟨h1, h2, R0, hR0, Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.hasCenter_of_dominates hc hd⟩

theorem isCenterOnModel_iff_of_isCenterOnModel (Cc : LogTaylorCalculus vk) (A : LocalizedFrame vk) {s s' : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hs' : A.IsStableIdeal s') {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) {R : Subalgebra vk.integer A.K} (h1 : IsCenterOnModel A.F s w R) (h2 : IsCenterOnModel A.F s' w R) :
    ∀ R', IsCenterOnModel A.F s w R' ↔ IsCenterOnModel A.F s' w R' := by
  intro R'
  constructor
  · intro h
    rwa [(Cc.cn.ex hs.1 hw).unique h h1]
  · intro h
    rwa [(Cc.cn.ex hs'.1 hw).unique h h2]

abbrev RoundData.roundFrame {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf vk A.K}
    (M : RoundData A B i T N ν I a b) : LocalizedFrame vk :=
  { K := B.K, j := B.j, F := M.C, c := M.c₁, pp := M.round.pp }

section
variable (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (Cc : LogTaylorCalculus vk) (h4 : WallBlowupTubeDescription vk) (h7 : WallBlowupIndependentOfRadius vk)
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N ν : ℕ} {I a b : IdealSheaf vk A.K}
include L Fm Cc h4 h7

theorem exists_common_center_of_equivalentAt (M0 Ml : RoundData A B i T N ν I a b) (hcube : IsCubeInOneVariable A B i T N) (hI : A.IsStableIdeal I) (ha : A.IsStableIdeal a)
    (hb : A.IsStableIdeal b) {s10 s1l : IdealSheaf vk A.K} (h10 : A.IsStableIdeal s10) (h1l : A.IsStableIdeal s1l) (l0 : IsLogRefinement A.F M0.s s10)
    (ll : IsLogRefinement A.F Ml.s s1l)
    (star : ∀ w ∈ A.F.tube A.variety, A.EquivalentAt s1l s10 w → ∃ R, IsCenterOnModel A.F Ml.s₂ w R ∧ IsCenterOnModel A.F M0.s₂ w R)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube)
    (hOl : A.BoundsIdealAt Ml.s a w ∧ A.BoundsIdealAt Ml.s b w ∧ maxTaylorCoeffNorm A.F Ml.s I (ν + 1) w = supNormOnBall A.F Ml.s I 1 w)
    (heq : A.EquivalentAt Ml.s M0.s w) :
    (A.BoundsIdealAt M0.s a w ∧ A.BoundsIdealAt M0.s b w ∧ maxTaylorCoeffNorm A.F M0.s I (ν + 1) w = supNormOnBall A.F M0.s I 1 w) ∧
    gammaRadius A M0.s₂ I (ν + 1) w = gammaRadius A Ml.s₂ I (ν + 1) w ∧
    ∀ u ∈ B.F.tube B.variety, IsRestriction i u w → u.v T = gammaRadius A Ml.s₂ I (ν + 1) w →
      ∃ z ∈ M0.C.X ∩ Ml.C.X, (∃ y ∈ M0.V ∩ Ml.V, Dominates z (y.map (i.restrictScalars vk.integer))) ∧ u ∈ B.F.tube {z} := by
  have hO0 : A.BoundsIdealAt M0.s a w ∧ A.BoundsIdealAt M0.s b w ∧ maxTaylorCoeffNorm A.F M0.s I (ν + 1) w = supNormOnBall A.F M0.s I 1 w := by
    have ev := Cc.see.eqv A Ml.s M0.s I Ml.hs M0.hs hI.1 w hw.1 heq
    refine ⟨Cc.see.trans A _ _ _ M0.hs Ml.hs ha w hw.1 heq.2 hOl.1,
      Cc.see.trans A _ _ _ M0.hs Ml.hs hb w hw.1 heq.2 hOl.2.1, ?_⟩
    rw [ev.1 (ν + 1), ev.2 1 zero_le_one le_rfl]
    exact hOl.2.2
  obtain ⟨hV0, hg0, -, -, -⟩ := mem_tube_and_equivalentAt_refinedModel L Fm Cc h4 M0 hI ha hb hw hO0
  obtain ⟨hVl, hgl, -, -, -⟩ := mem_tube_and_equivalentAt_refinedModel L Fm Cc h4 Ml hI ha hb hw hOl
  have e0 := (equivalentAt_and_hasLogCoordinatesAtCenter_of_isLogRefinement Cc A M0.hs h10 l0 hw.1 hg0).1
  have el := (equivalentAt_and_hasLogCoordinatesAtCenter_of_isLogRefinement Cc A Ml.hs h1l ll hw.1 hgl).1
  have e1 : A.EquivalentAt s1l s10 w :=
    equivalentAt_trans Cc A h1l Ml.hs h10 hw.1 ⟨el.2, el.1⟩ (equivalentAt_trans Cc A Ml.hs M0.hs h10 hw.1 heq e0)
  obtain ⟨Y, hYl, hY0⟩ := star w hw.1 e1
  have ciff := isCenterOnModel_iff_of_isCenterOnModel Cc A M0.hs₂ Ml.hs₂ hw.1 hY0 hYl
  have hgam := gammaRadius_congr A I (ν + 1) ciff
  refine ⟨hO0, hgam, fun u hub hr hv => ?_⟩
  obtain ⟨-, hCt0, -⟩ := mem_normalizedTube_and_wall_of_isRestriction L Fm Cc h4 M0 hcube hI ha hb hw hO0 hub hr (hv.trans hgam.symm)
  obtain ⟨-, -, z, hz, hzc⟩ := hCt0
  have hzX : z ∈ wallBlowup A B i T M0.s₂ M0.V M0.aG M0.bG M0.cG (ν + 1).factorial := by
    rw [← M0.round.X_eq]
    exact hz
  obtain ⟨-, ⟨y, hy, hd⟩, -⟩ := hzX
  have hyc : w.HasCenter y := hasCenter_of_isRestriction_of_dominates_map hr hzc hd
  have hyY : y = Y := (Cc.cn.ex M0.hs₂.1 hw.1).unique ⟨M0.rad.op.1 hy, hyc⟩ hY0
  obtain ⟨-, -, y', hy', hy'c⟩ := hVl
  have hy'Y : y' = Y := (Cc.cn.ex Ml.hs₂.1 hw.1).unique ⟨Ml.rad.op.1 hy', hy'c⟩ hYl
  rw [hyY] at hy hd
  rw [hy'Y] at hy'
  have hyV : Y ∈ M0.V ∩ Ml.V := ⟨hy, hy'⟩
  have hnorm : ∀ w' ∈ A.F.tube {Y}, A.idealNorm M0.aG w' * A.idealNorm Ml.bG w' = A.idealNorm Ml.aG w' * A.idealNorm M0.bG w' := by
    intro w' hw'
    obtain ⟨h1, h2, R, hR, hc⟩ := hw'
    rw [Set.mem_singleton_iff] at hR
    subst hR
    have t0 : w' ∈ A.F.tube M0.V := ⟨h1, h2, _, hy, hc⟩
    have tl : w' ∈ A.F.tube Ml.V := ⟨h1, h2, _, hy', hc⟩
    have tX := mem_tube_variety_of_subset_normalizedBlowup M0.rad.op.1 t0
    have ci := isCenterOnModel_iff_of_isCenterOnModel Cc A M0.hs₂ Ml.hs₂ tX ⟨M0.rad.op.1 hy, hc⟩ ⟨Ml.rad.op.1 hy', hc⟩
    have g := gammaRadius_congr A I (ν + 1) ci
    have q0 := (M0.gam w' t0).2.1
    have ql := (Ml.gam w' tl).2.1
    rw [g] at q0
    rw [← q0, ← ql]
    ring
  have hz' := h7 A B i T N M0.s₂ M0.V _ M0.aG M0.bG M0.cG Ml.s₂ Ml.V _ Ml.aG Ml.bG Ml.cG _ _ hcube M0.rad Ml.rad
    Y hyV (M0.prV Y hy).2.1 (M0.prV Y hy).2.2.1 (Ml.prV Y hy').2.1 (Ml.prV Y hy').2.2.1 hnorm z
    (by rw [← M0.round.X_eq]; exact hz) hd
  refine ⟨z, ⟨hz, by rw [Ml.round.X_eq]; exact hz'⟩, ⟨Y, hyV, hd⟩, hub.1, hub.2.1, z, rfl, hzc⟩
end
end HasPointwisePrincipalizationSuccOfLower
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
