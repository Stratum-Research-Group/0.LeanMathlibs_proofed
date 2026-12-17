import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwiseEquivalence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

open Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal in
theorem hasPointwiseRelativeExtensionOfUniform (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) : HasPointwiseRelativeExtensionOfUniform vk := by
  intro A m hcod hER J a b I₀ x' x hJ ha hb h₀ hx
  have st := (C.see.st A).2.2
  have hX1 : Real.exp x' < Real.exp ((x' + x) / 2) := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨N, U, U', n₁, n₂⟩ :=
    exists_pow_exp_neg_one_bounds (Real.exp_pos ((x' + x) / 2)) (Real.exp_lt_exp.2 (show (x' + x) / 2 < x by linarith))
  have ha' := isStableIdeal_powMulUniformizerPow L.standing_hypotheses A.c ha N U'
  have hb' := isStableIdeal_powMulUniformizerPow L.standing_hypotheses A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  obtain ⟨s₁, h₁, hr, hst⟩ := C.see.step A I₀ _ h₀ (st _ _ hE he).1
  have h₂ := (st _ _ h₁ he).1
  have pe : ∀ R ∈ normalizedBlowup A.variety (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))),
      IsPrincipalAt (pullback A.variety (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) R :=
    fun R hR => ((C.cn.pr_mul h₂.1 h₁.1 he.1 hR).1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 hR)).2
  have lo : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ Real.exp ((x' + x) / 2) * A.idealNorm b w →
      A.idealNorm (powMulUniformizerPow A.F a N U') w < A.idealNorm (powMulUniformizerPow A.F b N U) w := fun w hw h => by
    rw [idealNorm_powMulUniformizerPow L ha.1.1 hw, idealNorm_powMulUniformizerPow L hb.1.1 hw]
    exact pow_mul_exp_neg_one_pow_lt_of_le_mul (idealNorm_pos L hb.1 hw.1) (idealNorm_pos L ha.1 hw.1).le (Real.exp_pos _) n₁ h
  obtain ⟨o1, i1, t1⟩ := C.cn.opens h₂.1 ha'.1 hb'.1
    {R ∈ normalizedBlowup A.variety (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) |
      pullback A.variety (powMulUniformizerPow A.F b N U) R ⊆ pullback A.variety (powMulUniformizerPow A.F a N U') R} (by simp)
  obtain ⟨oG, iG, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ normalizedBlowup A.variety (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) | HasLogCoordinates (pullback A.variety A.F.π) R} (by simp)
  obtain ⟨oP, iP, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ normalizedBlowup A.variety (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) |
      IsPrincipalAt (pullback A.variety (idealMul J (idealMul a b))) R} (by simp)
  obtain ⟨⟨o2, i2⟩, -⟩ := C.cn.inter h₂.1 oG iG oP iP
  obtain ⟨-, oV, iV⟩ := C.cn.inter h₂.1 o1 i1 o2 i2
  obtain ⟨F', c', hX, hl, pp⟩ := Fm.locEx A _ (localizingOpen A (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U)))
    (idealMul J (idealMul a b)) (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U)) h₂ oV ⟨⊤, Or.inl t1⟩ iV
  obtain ⟨lf1, -, lf3, -, lf5, lf6, lf7⟩ := Fm.localization_properties A _ F' c' hl
  let B : LocalizedFrame vk := ⟨A.K, A.j, F', c', pp⟩
  have hn : B.degreeZeroTrdeg = A.degreeZeroTrdeg := by
    show F'.G.degreeZeroTrdeg.toNat = A.F.G.degreeZeroTrdeg.toNat
    rw [hl.G_eq]
  have hcB : B.CodimLE m := lf5 m hcod
  have eru : ValuationSpaceFamilies.StableBlowupConditions.ExtendsEquivalenceOnSector F' c' := hER B hn hcB
  obtain ⟨I', hI', seeAll, near⟩ := eru (pullback A.variety J) (pullback A.variety a) (pullback A.variety b) (fun R => (R : Set A.K))
    (Real.exp x') (Real.exp ((x' + x) / 2)) ((lf6 J hJ.1).2.1 hJ) ((lf6 a ha.1).2.1 ha) ((lf6 b hb.1).2.1 hb)
    (C.see.st B).1 (Real.exp_pos _) hX1 (hasNormalizedTubeNeighborhood_of_idealNorm_le L C Fm.localization_properties hJ ha hb ha' hb' h₂ pe hl pp hX lo)
  obtain ⟨I, d, hI, hext⟩ := lf7 I' hI'
  refine ⟨I, hI, fun w hw hyp => ?_⟩
  obtain ⟨R, hRV, cR⟩ := exists_mem_localizingOpen_isCenterOnModel L C hJ ha hb h₀ h₁ hr hst n₂ hw hyp
  have hwT : w ∈ F'.tube F'.X := lf1 ▸ ⟨hw.1.1, hw.1.2.1, R, hX ▸ hRV, cR.2⟩
  have hwL : w ∈ F'.normalizedTube := lf3 ▸ ⟨hw, hwT⟩
  refine ⟨(modelBoundsIdealAt_pullback_iff_boundsIdealAt L Fm.localization_properties hl hwT (hext w hwT).2 hJ.1).1 (seeAll w hwL), fun hle => ?_⟩
  have pa := idealNorm_pos L ha.1 hw.1
  have pb := idealNorm_pos L hb.1 hw.1
  have hle' := (log_sub_log_le_iff_le_exp_mul pa pb).1 hle
  obtain ⟨Nn, -, hwN, hall⟩ := near w hwL (by
    rw [((lf6 a ha.1).2.2 w hwT).1, ((lf6 b hb.1).2.2 w hwT).1]; exact hle')
  have peq := hall w ⟨hwN, hwL⟩
  have lt0 := lo w hw (hle'.trans (mul_le_mul_of_nonneg_right hX1.le pb.le))
  rw [idealNorm_powMulUniformizerPow L ha.1.1 hw, idealNorm_powMulUniformizerPow L hb.1.1 hw] at lt0
  obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 (lt_mul_of_pow_mul_exp_neg_one_pow_lt pb (Real.exp_pos x) n₂ lt0).le)
  have o := C.see.ops A I₀
  have sE : A.BoundsIdealAt I₀ (idealMul J (idealMul a b)) w :=
    ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
  have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (boundsIdealAt_powMulUniformizerPow C h₀ ha hw.1 sa N U') (boundsIdealAt_powMulUniformizerPow C h₀ hb hw.1 sb N U)
  obtain ⟨R₁, c₂, c₁, g, -, -, eq₀⟩ := exists_isCenterOnModel_mul_hasLogCoordinates L C h₀ hE he h₁ hr hst hw.1 sE se
  have hR₁ : R₁ ∈ F'.X := by
    rw [← (C.cn.ex h₂.1 hw.1).unique cR c₂, hX]; exact hRV
  exact equivalentAt_of_pointwiseEquivalent L C Fm.localization_properties h₀ h₁ he hI hl pp hI' hext hwL c₂ c₁ g hR₁ eq₀ se peq

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
