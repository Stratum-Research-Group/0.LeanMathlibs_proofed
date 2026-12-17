import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CubeModelCodimZero
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CommonCoordinateBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

set_option maxHeartbeats 1600000 in
theorem existsCubeModelOfBallRadius_of_codimLE_succ (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h1 : HasPointwiseRelativeExtensionOfUniform vk) (h2 : ExistsSliceIdealAtWallPoint vk) (h3 : ExistsWallBlowupCodimLE vk)
    (h4 : WallBlowupTubeDescription vk) (h5 : WallBlowupCompatibleWithCube vk) (h8 : ExistsLambdaRadius vk) (h9 : ExistsCubeInOneVariable vk) (A : LocalizedFrame vk) (m : ℕ)
    (hc : A.CodimLE (m + 1)) (hl : A.ExtendsEquivalenceBelowCodim (m + 1)) : A.ExistsCubeModelOfBallRadius := by
  intro t W K₀ ht hW _ hK
  obtain ⟨M₁, hM₁⟩ := L.model.piPow A.K A.j A.F W hW.1
  have hM0 : ∀ w ∈ A.F.tube A.variety, A.idealNorm A.F.π w ^ (M₁ + 1) ≤ A.idealNorm W w := fun w hw => by
    rw [← idealNorm_idealPow L A hw (isStableIdeal_boundaryIdeal C A)]
    exact idealNorm_mono (apply_subset_of_isCoherentIdealSheaf L A.F.var hW.1.1) (hM₁ (M₁ + 1) (Nat.le_succ _)) w
  have hM₁0 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
  refine ⟨M₁ + 1 + 4, -(((M₁ + 1 : ℕ) : ℝ) + 3), -(((M₁ + 1 : ℕ) : ℝ) + 2), by omega,
    by push_cast; linarith, by linarith, by push_cast; linarith, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cube_properties A B i ι v _ hcube
  have lam_st := (cf.2.2.2.2.2.1 default).1
  have lam_mono := (cf.2.2.2.2.2.1 default).2
  have stsB := cf.2.2.2.1 t ht
  have stsW := cf.2.2.2.1 W hW
  have sπ := isStableIdeal_boundaryIdeal C B
  have slev : B.IsStableIdeal (idealAdd (idealPow B.F.π (M₁ + 1 + 1)) (principalIdeal (v default))) := isStableIdeal_idealAdd C _ (isStableIdeal_idealPow C _ sπ _) lam_st
  obtain ⟨s, hs, hLR1, hPr1⟩ := C.see.step B (pullbackIdeal i A.variety t) _ stsB slev
  have sg2 : B.IsStableIdeal (idealAdd (principalIdeal (v default)) B.F.π) := isStableIdeal_idealAdd C _ lam_st sπ
  have hcond : ∀ w ∈ B.F.tube B.variety, HasLogCoordinatesAtCenter B.F s w → B.BoundsIdealAt s (principalIdeal (v default)) w ∧
      B.BoundsIdealAt s (idealAdd (principalIdeal (v default)) B.F.π) w ∧ B.idealNorm (principalIdeal (v default)) w ≤ B.idealNorm (idealAdd (principalIdeal (v default)) B.F.π) w := by
    intro w hw hg
    obtain ⟨R, hR, gR⟩ := hg
    obtain ⟨R0, hR0, hRR0⟩ := exists_dominates_of_mem_normalizedBlowup hR.1
    have pl : IsPrincipalAtCenter B.F s (principalIdeal (v default)) w :=
      ⟨R, hR, v default, (principalIdeal_isGeneratedByMonomialsAt L B hR0 (L.valuation_point.cen_loc hR.2) hRR0 (lam_mono R0 hR0)).2⟩
    have sl := C.cn.pr_see B.pp hs.1 lam_st.1 hw ⟨R, hR, gR⟩ pl
    have opsπ := C.see.ops B s B.F.π B.F.π hs.1 sπ.1 sπ.1 w hw
    have sp := (opsπ.2.2.2.2.2 ⟨R, hR, gR⟩).2
    refine ⟨sl, (C.see.ops B s (principalIdeal (v default)) B.F.π hs.1 lam_st.1 sπ.1 w hw).2.1 sl sp, ?_⟩
    rw [idealNorm_idealAdd L B hw lam_st sπ]; exact le_max_left _ _
  obtain ⟨a, b, c, M, d₁, d₂, d₃, d₄, ha, hb, hc', hM, hspec, hrad⟩ :=
    h8 B s (pullbackIdeal i A.variety W) (principalIdeal (v default)) (idealAdd (principalIdeal (v default)) B.F.π) hs stsW lam_st sg2 hcond
  obtain ⟨s', hs', hLR2, hPr2⟩ := C.see.step B s (idealMul (idealMul a (idealMul b c)) (idealAdd (principalIdeal (v default)) B.F.π)) hs
    (isStableIdeal_idealMul C _ (isStableIdeal_idealMul C _ ha (isStableIdeal_idealMul C _ hb hc')) sg2)
  have hRad := hrad s' hs' hLR2 hPr2
  obtain ⟨N₁, hN₁⟩ := L.model.piPow B.K B.j B.F a ha.1
  have hN' : ∀ w ∈ B.F.tube B.variety, B.idealNorm B.F.π w ^ (N₁ + 1) ≤ B.idealNorm a w := fun w hw => by
    rw [← idealNorm_idealPow L B hw sπ]; exact idealNorm_mono (apply_subset_of_isCoherentIdealSheaf L B.F.var ha.1.1) (hN₁ _ (Nat.le_succ _)) w
  obtain ⟨B', i', T, hcube'⟩ := h9 B (N₁ + 1) (Nat.succ_pos _)
  obtain ⟨Cf, c₀, c₁, hround, hcod1⟩ := h3 B B' i' T (N₁ + 1) s' _ _ a b c M 0 m hcube' hRad (cf.2.2.1 (m + 1) hc)
  let D : InductionLevelData A t W := ⟨M₁ + 1, B, i, ι, inferInstance, v, M₁ + 1 + 4, hcube, v default, s, s', a, b, c, M, d₁, d₂,
    d₃, d₄, fun x => by rw [Subsingleton.elim x default], hM0, lam_st, lam_mono, hs, hs', ha, hb, hc', hM, hLR1, hPr1,
    hLR2, hspec, hRad, B', i', T, N₁ + 1, hcube', hN', Cf, c₀, c₁, hround⟩
  have rt := h4 B B' i' T (N₁ + 1) s' D.dominatingModels D.twistedWallIdeal a b c M 0 Cf c₀ c₁ hround
  have cf' := Fm.cube_properties B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube'
  have hn2 : D.withBallChain.degreeZeroTrdeg = A.degreeZeroTrdeg := by
    have e1 : D.withBallChain.degreeZeroTrdeg = B'.degreeZeroTrdeg := by
      show Cf.G.degreeZeroTrdeg.toNat = B'.F.G.degreeZeroTrdeg.toNat
      rw [rt.1]
    rw [e1, cf'.1, cf.1]
  have hERp := h1 D.withBallChain m (fun w hw => hcod1 w hw) (fun B3 hB3 hcod3 => hl B3 m (hB3.trans hn2) rfl hcod3)
  obtain ⟨σ, hσ, hσspec⟩ := hERp D.withBallChain.unitIdeal D.pulledCommonCoordinateIdeal D.withBallChain.unitIdeal D.withBallChain.unitIdeal (-(((M₁ + 1 : ℕ) : ℝ) + 2)) (-(((M₁ + 1 : ℕ) : ℝ) + 1))
    (isStableIdeal_unitIdeal C _) (D.isStableIdeal_pulledCommonCoordinateIdeal L Fm h4) (isStableIdeal_unitIdeal C _) (isStableIdeal_unitIdeal C _) (by linarith)
  obtain ⟨σ', hσ', hσ'spec⟩ := h5 B B' i' T (N₁ + 1) s' D.dominatingModels D.twistedWallIdeal a b c M 0 Cf c₀ c₁ hround σ hσ
  obtain ⟨r, hr, hrspec⟩ := h2 B B' i' T (N₁ + 1) M a b (pullbackIdeal i A.variety t) (pullbackIdeal i A.variety W) σ' hcube' hM ha hb stsB stsW hσ'
  refine ⟨r, hr, ?_⟩
  intro u hu z hz
  have hu1 := hu.1
  have qs' := hs'.1
  have qsB := stsB.1
  have stp := fun {J : IdealSheaf vk B.K} (h : B.IsStableIdeal J) => cf'.2.2.2.1 J h
  have q1 := (isStableIdeal_unitIdeal C D.withBallChain).1
  have go : A.BoundsIdealAt t A.unitIdeal z → (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 1) → A.BallRadiusIsMonomialRoot t W z) →
      ∃ u', IsRestriction i' u' u ∧ u' ∈ B'.F.tube B'.variety ∧ u' ∈ Cf.tube Cf.X ∧ 0 ≤ u'.v T ∧ u'.v T ≤ 1 ∧
      u'.v T ^ M * B.idealNorm b u = B.idealNorm a u ∧ HasLogCoordinatesAtCenter B.F (pullbackIdeal i A.variety t) u ∧ HasLogCoordinatesAtCenter B.F s u ∧ HasLogCoordinatesAtCenter B.F s' u ∧
      B.EquivalentAt (pullbackIdeal i A.variety t) s u ∧ B.EquivalentAt s s' u ∧ B'.BoundsIdealAt σ' (pullbackIdeal i' B.variety s') u' ∧
      (u'.v T = 1 → B'.BoundsIdealAt (pullbackIdeal i' B.variety s') σ' u') ∧
      (∀ J, B.IsStableIdeal J → B'.BoundsIdealAt σ' (pullbackIdeal i' B.variety J) u' → B.BoundsIdealAt r J u) ∧
      (∀ s₀, (s₀ = pullbackIdeal i A.variety t ∨ s₀ = pullbackIdeal i A.variety W) → HasLogCoordinatesAtCenter B.F s₀ u → B'.EquivalentAt σ' (pullbackIdeal i' B.variety s₀) u' →
        B.EquivalentAt r s₀ u) ∧
      (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 2) → D.withBallChain.EquivalentAt σ D.withBallChain.unitIdeal u' ∧ B'.EquivalentAt D.roundingIdeal D.roundedWallIdeal u') := by
    intro hsee hkey
    obtain ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, hσ1, hsmall⟩ :=
      D.exists_lift_of_boundsIdealAt_restriction L Fm C h4 ht hW hσspec hu hz hsee hkey
    have hGdσ : HasLogCoordinatesAtCenter Cf σ u' := ((C.see.ops D.withBallChain σ D.withBallChain.unitIdeal D.withBallChain.unitIdeal hσ.1 q1 q1 u' hu'C).2.2.2.1).1 hσ1
    obtain ⟨sS', sA, sBb, hTimp, -⟩ := (hσ'spec u' hu'C).2.2.2 hGdσ
    have hsl := hrspec u' u ⟨⟨hu'B, hu1, hr', hTeq⟩, sA, sBb⟩
    exact ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, hsl.1, hsl.2, hsmall⟩
  have seeB := fun {u' : B'.Point} (hr' : IsRestriction i' u' u) (hu'B : u' ∈ B'.F.tube B'.variety) (hgs : HasLogCoordinatesAtCenter B.F s u)
      (hgs' : HasLogCoordinatesAtCenter B.F s' u) (hE1 : B.EquivalentAt (pullbackIdeal i A.variety t) s u) (hE2 : B.EquivalentAt s s' u)
      (sS' : B'.BoundsIdealAt σ' (pullbackIdeal i' B.variety s') u') =>
    C.see.trans B' σ' _ _ hσ' (stp hs') (stp stsB) u' hu'B sS'
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' s' (pullbackIdeal i A.variety t) qs' qsB u' hu'B u hr' hgs').2
        (C.see.trans B s' s _ hs' hs stsB u hu1 hE2.2 hE1.2))
  intro l
  refine ⟨fun hz0 _ => ?_, fun hsee hl1 => ?_, fun hz0 _ hl3 => ?_⟩
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, -, -, -, -, -, hgs, hgs', hE1, hE2, sS', -, hsl1, -, -⟩ := go hsee (fun _ => hrho)
    exact hsl1 _ stsB (seeB hr' hu'B hgs hgs' hE1 hE2 sS')
  · have hl1' : -1 ≤ Real.log (u.v D.lam) := hl1
    obtain ⟨u', hr', hu'B, -, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, -, hsl2, -⟩ :=
      go hsee (fun hle => by exfalso; push_cast at hle; linarith)
    have hvl : 0 < u.v D.lam := D.commonCoordinate_pos L hu1
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    have hlm : B.idealNorm (principalIdeal (v default)) u = u.v (v default) := idealNorm_principalIdeal L B.F.var hR₀ hcR₀ (lam_mono R₀ hR₀).1
    have hπu : B.idealNorm B.F.π u = Real.exp (-1) := hu.2
    have hge : Real.exp (-1) ≤ u.v (v default) := (Real.le_log_iff_exp_le hvl).1 hl1'
    have hg2 : B.idealNorm (idealAdd (principalIdeal (v default)) B.F.π) u = u.v (v default) := by
      rw [idealNorm_idealAdd L B hu1 lam_st sπ, hlm, hπu]; exact max_eq_left hge
    have ht0 : B.idealNorm (principalIdeal (v default)) u / B.idealNorm (idealAdd (principalIdeal (v default)) B.F.π) u = 1 := by
      rw [hg2, hlm]; exact div_self hvl.ne'
    have h1' := (hspec u hu1 hgs).2.2 (u'.v T) hT0 hTeq 1 zero_le_one le_rfl
    rw [ht0] at h1'
    have hT : u'.v T = 1 := le_antisymm hT1 (h1'.1 le_rfl)
    refine hsl2 _ (Or.inl rfl) hgsB ⟨seeB hr' hu'B hgs hgs' hE1 hE2 sS', ?_⟩
    exact C.see.trans B' _ (pullbackIdeal i' B.variety s') σ' (stp stsB) (stp hs') hσ' u' hu'B
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' (pullbackIdeal i A.variety t) s' qsB qs' u' hu'B u hr' hgsB).2
        (C.see.trans B _ s s' stsB hs hs' u hu1 hE1.1 hE2.1)) (hTimp hT)
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, hu'C, -, -, -, -, -, -, -, -, -, -, -, hsl2, hsmall⟩ := go hsee (fun _ => hrho)
    obtain ⟨hEσ, hEz⟩ := hsmall hl3
    have hgsW : HasLogCoordinatesAtCenter B.F (pullbackIdeal i A.variety W) u := (Fm.cubeGood A B i ι v _ hcube W hW.1 u hu1 z hz (hasLogCoordinatesAtCenter_of_ballRadiusIsMonomialRoot hrho)).1
    have hrt := rt.2.2.2.2.2.2 u' hu'C
    have hEσRI : B'.EquivalentAt σ' D.roundingIdeal u' := (hσ'spec u' hu'C).2.2.1 D.withBallChain.unitIdeal (isStableIdeal_unitIdeal C D.withInitialChain) hEσ D.roundingIdeal (D.isStableIdeal_definingIdeal Fm C)
      (fun R => ((hrt R).2.symm.trans (hrt R).1))
    have sRI := D.isStableIdeal_definingIdeal Fm C
    have sWW := stp stsW
    exact hsl2 _ (Or.inr rfl) hgsW ⟨C.see.trans B' σ' D.roundingIdeal _ hσ' sRI sWW u' hu'B hEσRI.1 hEz.1,
      C.see.trans B' _ D.roundingIdeal σ' sWW sRI hσ' u' hu'B hEz.2 hEσRI.2⟩

end ExistsCubeModelOfBallRadiusOfCodim

variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem existsCubeModelOfBallRadiusOfCodim_of_wallBlowup (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (h1 : HasPointwiseRelativeExtensionOfUniform vk) (h2 : ExistsSliceIdealAtWallPoint vk) (h3 : ExistsWallBlowupCodimLE vk)
    (h4 : WallBlowupTubeDescription vk) (h5 : WallBlowupCompatibleWithCube vk) (h8 : ExistsLambdaRadius vk) (h9 : ExistsCubeInOneVariable vk) : ExistsCubeModelOfBallRadiusOfCodim vk := by
  intro A m hc hl
  cases m with
  | zero => exact ExistsCubeModelOfBallRadiusOfCodim.existsCubeModelOfBallRadius_of_codimLE_zero Fm C A hc
  | succ m => exact ExistsCubeModelOfBallRadiusOfCodim.existsCubeModelOfBallRadius_of_codimLE_succ L Fm C h1 h2 h3 h4 h5 h8 h9 A m hc hl

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
