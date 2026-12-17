import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CubeIdealOfBallRadius
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.CoordinateNormBounds
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

set_option maxHeartbeats 1600000 in
theorem existsCubeIdealOfBallRadius_of_hasCodimLE_succ (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSliceAtWallPoint k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h8 : ExistsLambdaRadius k) (h9 : ExistsCubeOneVariable k) (A : LocalizedFrame k) (m : ℕ)
    (hc : A.HasCodimLE (m + 1)) (hl : A.ResolvedInLowerCodim (m + 1)) : A.ExistsCubeIdealOfBallRadius := by
  intro t W K₀ ht hW _ hK
  obtain ⟨M₁, hM₁⟩ := L.model.piPow A.K A.j A.F W hW.1
  have hM0 : ∀ w ∈ A.F.tube A.space, A.idealNorm A.F.π w ^ (M₁ + 1) ≤ A.idealNorm W w := fun w hw => by
    rw [← idealNorm_powIdeal L A hw (isStable_boundaryIdeal C A)]
    exact idealNorm_le_of_subset (subset_of_isCoherentIdeal L A.F.var hW.1.1) (hM₁ (M₁ + 1) (Nat.le_succ _)) w
  have hM₁0 : (0 : ℝ) ≤ M₁ := Nat.cast_nonneg _
  refine ⟨M₁ + 1 + 4, -(((M₁ + 1 : ℕ) : ℝ) + 3), -(((M₁ + 1 : ℕ) : ℝ) + 2), by omega,
    by push_cast; linarith, by linarith, by push_cast; linarith, ?_⟩
  intro B i ι _ _ v hcube
  have cf := Fm.cubeProperties A B i ι v _ hcube
  have lam_st := (cf.2.2.2.2.2.1 default).1
  have lam_mono := (cf.2.2.2.2.2.1 default).2
  have stsB := cf.2.2.2.1 t ht
  have stsW := cf.2.2.2.1 W hW
  have sπ := isStable_boundaryIdeal C B
  have slev : B.IsStable (addIdeal (powIdeal B.F.π (M₁ + 1 + 1)) (principalIdeal (v default))) := isStable_addIdeal C _ (isStable_powIdeal C _ sπ _) lam_st
  obtain ⟨s, hs, hLR1, hPr1⟩ := C.see.step B (pullbackIdeal i A.space t) _ stsB slev
  have sg2 : B.IsStable (addIdeal (principalIdeal (v default)) B.F.π) := isStable_addIdeal C _ lam_st sπ
  have hcond : ∀ w ∈ B.F.tube B.space, IsLogRegularAtCenter B.F s w → B.IsDominatedAt s (principalIdeal (v default)) w ∧
      B.IsDominatedAt s (addIdeal (principalIdeal (v default)) B.F.π) w ∧ B.idealNorm (principalIdeal (v default)) w ≤ B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) w := by
    intro w hw hg
    obtain ⟨R, hR, gR⟩ := hg
    obtain ⟨R0, hR0, hRR0⟩ := exists_dominates_of_mem_normalizedBlowup hR.1
    have pl : IsPrincipalAtCenter B.F s (principalIdeal (v default)) w :=
      ⟨R, hR, v default, (principalIdeal_isGeneratedByMonomials L B hR0 (L.valuation_point.cen_loc hR.2) hRR0 (lam_mono R0 hR0)).2⟩
    have sl := C.cn.pr_see B.pp hs.1 lam_st.1 hw ⟨R, hR, gR⟩ pl
    have opsπ := C.see.ops B s B.F.π B.F.π hs.1 sπ.1 sπ.1 w hw
    have sp := (opsπ.2.2.2.2.2 ⟨R, hR, gR⟩).2
    refine ⟨sl, (C.see.ops B s (principalIdeal (v default)) B.F.π hs.1 lam_st.1 sπ.1 w hw).2.1 sl sp, ?_⟩
    rw [idealNorm_addIdeal L B hw lam_st sπ]; exact le_max_left _ _
  obtain ⟨a, b, c, M, d₁, d₂, d₃, d₄, ha, hb, hc', hM, hspec, hrad⟩ :=
    h8 B s (pullbackIdeal i A.space W) (principalIdeal (v default)) (addIdeal (principalIdeal (v default)) B.F.π) hs stsW lam_st sg2 hcond
  obtain ⟨s', hs', hLR2, hPr2⟩ := C.see.step B s (mulIdeal (mulIdeal a (mulIdeal b c)) (addIdeal (principalIdeal (v default)) B.F.π)) hs
    (isStable_mulIdeal C _ (isStable_mulIdeal C _ ha (isStable_mulIdeal C _ hb hc')) sg2)
  have hRad := hrad s' hs' hLR2 hPr2
  obtain ⟨N₁, hN₁⟩ := L.model.piPow B.K B.j B.F a ha.1
  have hN' : ∀ w ∈ B.F.tube B.space, B.idealNorm B.F.π w ^ (N₁ + 1) ≤ B.idealNorm a w := fun w hw => by
    rw [← idealNorm_powIdeal L B hw sπ]; exact idealNorm_le_of_subset (subset_of_isCoherentIdeal L B.F.var ha.1.1) (hN₁ _ (Nat.le_succ _)) w
  obtain ⟨B', i', T, hcube'⟩ := h9 B (N₁ + 1) (Nat.succ_pos _)
  obtain ⟨Cf, c₀, c₁, hround, hcod1⟩ := h3 B B' i' T (N₁ + 1) s' _ _ a b c M 0 m hcube' hRad (cf.2.2.1 (m + 1) hc)
  let D : InductionStepData A t W := ⟨M₁ + 1, B, i, ι, inferInstance, v, M₁ + 1 + 4, hcube, v default, s, s', a, b, c, M, d₁, d₂,
    d₃, d₄, fun x => by rw [Subsingleton.elim x default], hM0, lam_st, lam_mono, hs, hs', ha, hb, hc', hM, hLR1, hPr1,
    hLR2, hspec, hRad, B', i', T, N₁ + 1, hcube', hN', Cf, c₀, c₁, hround⟩
  have rt := h4 B B' i' T (N₁ + 1) s' D.dominatingSpace D.twistedPullbackWeightIdeal a b c M 0 Cf c₀ c₁ hround
  have cf' := Fm.cubeProperties B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube'
  have hn2 : D.frameWithBallChain.effectiveDim = A.effectiveDim := by
    have e1 : D.frameWithBallChain.effectiveDim = B'.effectiveDim := by
      show Cf.G.effectiveDimension.toNat = B'.F.G.effectiveDimension.toNat
      rw [rt.1]
    rw [e1, cf'.1, cf.1]
  have hERp := h1 D.frameWithBallChain m (fun w hw => hcod1 w hw) (fun B3 hB3 hcod3 => hl B3 m (hB3.trans hn2) rfl hcod3)
  obtain ⟨σ, hσ, hσspec⟩ := hERp D.frameWithBallChain.oneIdeal D.coordinateIdealOnRounding D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal (-(((M₁ + 1 : ℕ) : ℝ) + 2)) (-(((M₁ + 1 : ℕ) : ℝ) + 1))
    (isStable_oneIdeal C _) (D.isStable_coordinateIdealOnRounding L Fm h4) (isStable_oneIdeal C _) (isStable_oneIdeal C _) (by linarith)
  obtain ⟨σ', hσ', hσ'spec⟩ := h5 B B' i' T (N₁ + 1) s' D.dominatingSpace D.twistedPullbackWeightIdeal a b c M 0 Cf c₀ c₁ hround σ hσ
  obtain ⟨r, hr, hrspec⟩ := h2 B B' i' T (N₁ + 1) M a b (pullbackIdeal i A.space t) (pullbackIdeal i A.space W) σ' hcube' hM ha hb stsB stsW hσ'
  refine ⟨r, hr, ?_⟩
  intro u hu z hz
  have hu1 := hu.1
  have qs' := hs'.1
  have qsB := stsB.1
  have stp := fun {J : IdealSheaf k B.K} (h : B.IsStable J) => cf'.2.2.2.1 J h
  have q1 := (isStable_oneIdeal C D.frameWithBallChain).1
  have go : A.IsDominatedAt t A.oneIdeal z → (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 1) → A.HasBallRadius t W z) →
      ∃ u', IsRestriction i' u' u ∧ u' ∈ B'.F.tube B'.space ∧ u' ∈ Cf.tube Cf.X ∧ 0 ≤ u'.v T ∧ u'.v T ≤ 1 ∧
      u'.v T ^ M * B.idealNorm b u = B.idealNorm a u ∧ IsLogRegularAtCenter B.F (pullbackIdeal i A.space t) u ∧ IsLogRegularAtCenter B.F s u ∧ IsLogRegularAtCenter B.F s' u ∧
      B.IsEquivalentAt (pullbackIdeal i A.space t) s u ∧ B.IsEquivalentAt s s' u ∧ B'.IsDominatedAt σ' (pullbackIdeal i' B.space s') u' ∧
      (u'.v T = 1 → B'.IsDominatedAt (pullbackIdeal i' B.space s') σ' u') ∧
      (∀ J, B.IsStable J → B'.IsDominatedAt σ' (pullbackIdeal i' B.space J) u' → B.IsDominatedAt r J u) ∧
      (∀ s₀, (s₀ = pullbackIdeal i A.space t ∨ s₀ = pullbackIdeal i A.space W) → IsLogRegularAtCenter B.F s₀ u → B'.IsEquivalentAt σ' (pullbackIdeal i' B.space s₀) u' →
        B.IsEquivalentAt r s₀ u) ∧
      (Real.log (u.v D.lam) ≤ -(((M₁ + 1 : ℕ) : ℝ) + 2) → D.frameWithBallChain.IsEquivalentAt σ D.frameWithBallChain.oneIdeal u' ∧ B'.IsEquivalentAt D.roundedIdeal D.roundingPullbackWeightIdeal u') := by
    intro hsee hkey
    obtain ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, hσ1, hsmall⟩ :=
      D.exists_lift_of_isDominatedAt_restriction L Fm C h4 ht hW hσspec hu hz hsee hkey
    have hGdσ : IsLogRegularAtCenter Cf σ u' := ((C.see.ops D.frameWithBallChain σ D.frameWithBallChain.oneIdeal D.frameWithBallChain.oneIdeal hσ.1 q1 q1 u' hu'C).2.2.2.1).1 hσ1
    obtain ⟨sS', sA, sBb, hTimp, -⟩ := (hσ'spec u' hu'C).2.2.2 hGdσ
    have hsl := hrspec u' u ⟨⟨hu'B, hu1, hr', hTeq⟩, sA, sBb⟩
    exact ⟨u', hr', hu'B, hu'C, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, hsl.1, hsl.2, hsmall⟩
  have seeB := fun {u' : B'.Point} (hr' : IsRestriction i' u' u) (hu'B : u' ∈ B'.F.tube B'.space) (hgs : IsLogRegularAtCenter B.F s u)
      (hgs' : IsLogRegularAtCenter B.F s' u) (hE1 : B.IsEquivalentAt (pullbackIdeal i A.space t) s u) (hE2 : B.IsEquivalentAt s s' u)
      (sS' : B'.IsDominatedAt σ' (pullbackIdeal i' B.space s') u') =>
    C.see.trans B' σ' _ _ hσ' (stp hs') (stp stsB) u' hu'B sS'
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' s' (pullbackIdeal i A.space t) qs' qsB u' hu'B u hr' hgs').2
        (C.see.trans B s' s _ hs' hs stsB u hu1 hE2.2 hE1.2))
  intro l
  refine ⟨fun hz0 _ => ?_, fun hsee hl1 => ?_, fun hz0 _ hl3 => ?_⟩
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, -, -, -, -, -, hgs, hgs', hE1, hE2, sS', -, hsl1, -, -⟩ := go hsee (fun _ => hrho)
    exact hsl1 _ stsB (seeB hr' hu'B hgs hgs' hE1 hE2 sS')
  · have hl1' : -1 ≤ Real.log (u.v D.lam) := hl1
    obtain ⟨u', hr', hu'B, -, hT0, hT1, hTeq, hgsB, hgs, hgs', hE1, hE2, sS', hTimp, -, hsl2, -⟩ :=
      go hsee (fun hle => by exfalso; push_cast at hle; linarith)
    have hvl : 0 < u.v D.lam := D.coordinate_pos L hu1
    obtain ⟨R₀, hR₀, hcR₀⟩ := hu1.2.2
    have hlm : B.idealNorm (principalIdeal (v default)) u = u.v (v default) := idealNorm_principalIdeal L B.F.var hR₀ hcR₀ (lam_mono R₀ hR₀).1
    have hπu : B.idealNorm B.F.π u = Real.exp (-1) := hu.2
    have hge : Real.exp (-1) ≤ u.v (v default) := (Real.le_log_iff_exp_le hvl).1 hl1'
    have hg2 : B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) u = u.v (v default) := by
      rw [idealNorm_addIdeal L B hu1 lam_st sπ, hlm, hπu]; exact max_eq_left hge
    have ht0 : B.idealNorm (principalIdeal (v default)) u / B.idealNorm (addIdeal (principalIdeal (v default)) B.F.π) u = 1 := by
      rw [hg2, hlm]; exact div_self hvl.ne'
    have h1' := (hspec u hu1 hgs).2.2 (u'.v T) hT0 hTeq 1 zero_le_one le_rfl
    rw [ht0] at h1'
    have hT : u'.v T = 1 := le_antisymm hT1 (h1'.1 le_rfl)
    refine hsl2 _ (Or.inl rfl) hgsB ⟨seeB hr' hu'B hgs hgs' hE1 hE2 sS', ?_⟩
    exact C.see.trans B' _ (pullbackIdeal i' B.space s') σ' (stp stsB) (stp hs') hσ' u' hu'B
      ((C.see.up B B' i' Unit (fun _ => T) (fun _ => N₁ + 1) hcube' (pullbackIdeal i A.space t) s' qsB qs' u' hu'B u hr' hgsB).2
        (C.see.trans B _ s s' stsB hs hs' u hu1 hE1.1 hE2.1)) (hTimp hT)
  · obtain ⟨hsee, hrho⟩ := hK z hz0
    obtain ⟨u', hr', hu'B, hu'C, -, -, -, -, -, -, -, -, -, -, -, hsl2, hsmall⟩ := go hsee (fun _ => hrho)
    obtain ⟨hEσ, hEz⟩ := hsmall hl3
    have hgsW : IsLogRegularAtCenter B.F (pullbackIdeal i A.space W) u := (Fm.cubeGood A B i ι v _ hcube W hW.1 u hu1 z hz (isLogRegularAtCenter_of_hasBallRadius hrho)).1
    have hrt := rt.2.2.2.2.2.2 u' hu'C
    have hEσRI : B'.IsEquivalentAt σ' D.roundedIdeal u' := (hσ'spec u' hu'C).2.2.1 D.frameWithBallChain.oneIdeal (isStable_oneIdeal C D.frameWithInitialChain) hEσ D.roundedIdeal (D.isStable_roundedIdeal Fm C)
      (fun R => ((hrt R).2.symm.trans (hrt R).1))
    have sRI := D.isStable_roundedIdeal Fm C
    have sWW := stp stsW
    exact hsl2 _ (Or.inr rfl) hgsW ⟨C.see.trans B' σ' D.roundedIdeal _ hσ' sRI sWW u' hu'B hEσRI.1 hEz.1,
      C.see.trans B' _ D.roundedIdeal σ' sWW sRI hσ' u' hu'B hEz.2 hEσRI.2⟩

end SliceConditionOfLowerCodim

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem sliceConditionOfLowerCodim_of_existsRoundCodimDrop (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h1 : PointwiseRelativeSeeingOfUniform k) (h2 : ExistsSliceAtWallPoint k) (h3 : ExistsRoundCodimDrop k)
    (h4 : RoundTubeProperties k) (h5 : RoundOnCube k) (h8 : ExistsLambdaRadius k) (h9 : ExistsCubeOneVariable k) : SliceConditionOfLowerCodim k := by
  intro A m hc hl
  cases m with
  | zero => exact SliceConditionOfLowerCodim.existsCubeIdealOfBallRadius_of_hasCodimLE_zero Fm C A hc
  | succ m => exact SliceConditionOfLowerCodim.existsCubeIdealOfBallRadius_of_hasCodimLE_succ L Fm C h1 h2 h3 h4 h5 h8 h9 A m hc hl

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
