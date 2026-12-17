import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.CenterOnModel
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem log_sub_log_le_iff_le_exp_mul {α β t : ℝ} (ha : 0 < α) (hb : 0 < β) : Real.log α - Real.log β ≤ t ↔ α ≤ Real.exp t * β := by
  rw [sub_le_iff_le_add, Real.log_le_iff_le_exp ha, Real.exp_add, Real.exp_log hb]

theorem idealNorm_pos (L : AlgebraicLemmas vk) {A : LocalizedFrame vk} {J : IdealSheaf vk A.K} (hJ : A.F.IsAdmissibleIdeal A.variety J) {w : A.Point} (hw : w ∈ A.F.tube A.variety) :
    0 < A.idealNorm J w := by
  obtain ⟨R₀, C⟩ := exists_hasUniqueCenterIn L.standing_hypotheses hw
  exact (C.exists_toFun_eq_idealNorm_and_le L.standing_hypotheses hJ).2.1

theorem boundsIdealAt_idealPow (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a : IdealSheaf vk A.K} (hs : A.F.IsAdmissibleIdeal A.variety s) (ha : A.F.IsAdmissibleIdeal A.variety a) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h : A.BoundsIdealAt s a w) (n : ℕ) : A.BoundsIdealAt s (idealPow a n) w := by
  have o := C.see.ops A s a a hs ha ha w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [idealPow_zero]; exact o.2.2.2.1.2 (o.2.2.2.2.1 h)
  · exact (o.2.2.1 n hn).2 h

theorem boundsIdealAt_powMulUniformizerPow (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h : A.BoundsIdealAt s a w) (N U : ℕ) : A.BoundsIdealAt s (powMulUniformizerPow A.F a N U) w := by
  have st := C.see.st A
  have hπ := st.2.1
  have gd := (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h
  have sπ := ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 gd).2
  exact ((C.see.ops A s _ _ hs.1 ((st.2.2 a a ha ha).2.2 N).1 ((st.2.2 _ _ hπ hπ).2.2 U).1 w hw).1).2
    ⟨boundsIdealAt_idealPow C hs.1 ha.1 hw h N, boundsIdealAt_idealPow C hs.1 hπ.1 hw sπ U⟩

def localizingOpen (A : LocalizedFrame vk) (s₂ E a' b' : IdealSheaf vk A.K) : ModelSpace vk A.K :=
  {R ∈ normalizedBlowup A.variety s₂ | pullback A.variety b' R ⊆ pullback A.variety a' R} ∪
    ({R ∈ normalizedBlowup A.variety s₂ | HasLogCoordinates A.boundaryIdeal R} ∩ {R ∈ normalizedBlowup A.variety s₂ | IsPrincipalAt (pullback A.variety E) R})

theorem mem_tube_singleton_of_hasCenter {A : LocalizedFrame vk} {w : A.Point} (hw : w ∈ A.F.tube A.variety) {R} (c : w.HasCenter R) : w ∈ A.F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, c⟩

theorem exists_mem_localizingOpen_isCenterOnModel (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {J a b I₀ s₁ : IdealSheaf vk A.K} {x : ℝ} {N U U' : ℕ}
    (hJ : A.IsStableIdeal J) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (h₀ : A.IsStableIdeal I₀) (h₁ : A.IsStableIdeal s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.variety, A.BoundsIdealAt I₀ (idealMul (idealMul J (idealMul a b)) (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) w →
      IsPrincipalAtCenter A.F s₁ (idealMul (idealMul J (idealMul a b)) (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) w)
    (n₂ : Real.exp (-1) ^ U ≤ Real.exp x ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    {w : A.Point} (hw : w ∈ A.F.normalizedTube) (hyp : A.logNorm a w - A.logNorm b w ≤ x → A.BoundsIdealAt I₀ J w ∧ A.BoundsIdealAt I₀ a w ∧ A.BoundsIdealAt I₀ b w) :
    ∃ R ∈ localizingOpen A (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) (idealMul J (idealMul a b)) (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U),
      IsCenterOnModel A.F (idealMul s₁ (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) w R := by
  have st := (C.see.st A).2.2
  have ha' := isStableIdeal_powMulUniformizerPow L.standing_hypotheses A.c ha N U'
  have hb' := isStableIdeal_powMulUniformizerPow L.standing_hypotheses A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  have h₂ := (st _ _ h₁ he).1
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw.1
  have pe : IsPrincipalAt (pullback A.variety (idealAdd (powMulUniformizerPow A.F a N U') (powMulUniformizerPow A.F b N U))) R₂ :=
    ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 (isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1)).2
  by_cases hc : A.idealNorm (powMulUniformizerPow A.F b N U) w ≤ A.idealNorm (powMulUniformizerPow A.F a N U') w
  · refine ⟨R₂, Or.inl ⟨c₂.1, ?_⟩, c₂⟩
    exact (C.cn.level h₂.1 ha'.1 hb'.1 c₂.1 pe (mem_tube_singleton_of_hasCenter hw.1 c₂.2)).2 hc
  · replace hc := not_le.1 hc
    rw [idealNorm_powMulUniformizerPow L ha.1.1 hw, idealNorm_powMulUniformizerPow L hb.1.1 hw] at hc
    have pa := idealNorm_pos L ha.1 hw.1
    have pb := idealNorm_pos L hb.1 hw.1
    have lt := lt_mul_of_pow_mul_exp_neg_one_pow_lt pb (Real.exp_pos x) n₂ hc
    obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 lt.le)
    have o := C.see.ops A I₀
    have sE : A.BoundsIdealAt I₀ (idealMul J (idealMul a b)) w :=
      ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
    have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (boundsIdealAt_powMulUniformizerPow C h₀ ha hw.1 sa N U') (boundsIdealAt_powMulUniformizerPow C h₀ hb hw.1 sb N U)
    obtain ⟨R, c, -, g, pE, -, -⟩ := exists_isCenterOnModel_mul_hasLogCoordinates L C h₀ hE he h₁ hr hst hw.1 sE se
    exact ⟨R, Or.inr ⟨⟨c.1, g⟩, ⟨c.1, pE⟩⟩, c⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
