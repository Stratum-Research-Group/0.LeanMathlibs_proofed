import Desingularization.SemistableReduction.LocalDominatingModels.LocalizingOpens
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.ModelCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J : Desingularization.LogRegularModels.IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) {w : A.Point} (hw : w ∈ A.F.tube A.space) :
    0 < A.idealNorm J w := by
  obtain ⟨R₀, C⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.exists_hasUniqueCenter L.resolutionHypotheses_of_logRegularChartProperties hw
  exact (C.exists_eq_idealNorm_and_pos_and_le_of_blockChain L.resolutionHypotheses_of_logRegularChartProperties hJ).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) (ha : A.F.IsAdmissibleIdeal A.space a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.ModelBoundsTaylorNorm s a w) (n : ℕ) : A.ModelBoundsTaylorNorm s (powIdeal a n) w := by
  have o := C.see.ops A s a a hs ha ha w hw
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [powIdeal_zero]; exact o.2.2.2.1.2 (o.2.2.2.2.1 h)
  · exact (o.2.2.1 n hn).2 h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powMulPowUniformizer (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.ModelBoundsTaylorNorm s a w) (N U : ℕ) : A.ModelBoundsTaylorNorm s (powMulPowUniformizer A.F a N U) w := by
  have st := C.see.st A
  have hπ := st.2.1
  have gd := (C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1 h
  have sπ := ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 gd).2
  exact ((C.see.ops A s _ _ hs.1 ((st.2.2 a a ha ha).2.2 N).1 ((st.2.2 _ _ hπ hπ).2.2 U).1 w hw).1).2
    ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powIdeal C hs.1 ha.1 hw h N, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powIdeal C hs.1 hπ.1 hw sπ U⟩

def _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.localizingOpen (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (s₂ E a' b' : Desingularization.LogRegularModels.IdealSheaf k A.K) : Desingularization.LogRegularModels.Model k A.K :=
  {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s₂ | pullback A.space b' R ⊆ Desingularization.LogRegularModels.pullback A.space a' R} ∪
    ({R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s₂ | IsLogRegular A.uniformizerIdeal R} ∩ {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s₂ | IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space E) R})

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.mem_tube_singleton_of_hasCenter {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {w : A.Point} (hw : w ∈ A.F.tube A.space) {R} (c : w.HasCenter R) : w ∈ A.F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, c⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.exists_mem_localizingOpen_isModelCenter (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J a b I₀ s₁ : Desingularization.LogRegularModels.IdealSheaf k A.K} {x : ℝ} {N U U' : ℕ}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (h₀ : A.IsStable I₀) (h₁ : A.IsStable s₁) (hr : IsLogRefinement A.F I₀ s₁)
    (hst : ∀ w ∈ A.F.tube A.space, A.ModelBoundsTaylorNorm I₀ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) w →
      IsPrincipalAtCenterOnBlowup A.F s₁ (mulIdeal (mulIdeal J (mulIdeal a b)) (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) w)
    (n₂ : Real.exp (-1) ^ U ≤ Real.exp x ^ N * Real.exp (-1) ^ U' * Real.exp (-1))
    {w : A.Point} (hw : w ∈ A.F.link) (hyp : A.logNorm a w - A.logNorm b w ≤ x → A.ModelBoundsTaylorNorm I₀ J w ∧ A.ModelBoundsTaylorNorm I₀ a w ∧ A.ModelBoundsTaylorNorm I₀ b w) :
    ∃ R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.localizingOpen A (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) (mulIdeal J (mulIdeal a b)) (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U),
      IsCenterOnNormalizedBlowup A.F (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) w R := by
  have st := (C.see.st A).2.2
  have ha' := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer L.resolutionHypotheses_of_logRegularChartProperties A.c ha N U'
  have hb' := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer L.resolutionHypotheses_of_logRegularChartProperties A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  have h₂ := (st _ _ h₁ he).1
  obtain ⟨R₂, c₂, -⟩ := C.cn.ex h₂.1 hw.1
  have pe : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) R₂ :=
    ((C.cn.pr_mul h₂.1 h₁.1 he.1 c₂.1).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 c₂.1)).2
  by_cases hc : A.idealNorm (powMulPowUniformizer A.F b N U) w ≤ A.idealNorm (powMulPowUniformizer A.F a N U') w
  · refine ⟨R₂, Or.inl ⟨c₂.1, ?_⟩, c₂⟩
    exact (C.cn.level h₂.1 ha'.1 hb'.1 c₂.1 pe (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.mem_tube_singleton_of_hasCenter hw.1 c₂.2)).2 hc
  · replace hc := not_le.1 hc
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L ha.1.1 hw, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L hb.1.1 hw] at hc
    have pa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L ha.1 hw.1
    have pb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L hb.1 hw.1
    have lt := lt_mul_of_pow_mul_exp_neg_one_pow_lt pb (Real.exp_pos x) n₂ hc
    obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 lt.le)
    have o := C.see.ops A I₀
    have sE : A.ModelBoundsTaylorNorm I₀ (mulIdeal J (mulIdeal a b)) w :=
      ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
    have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powMulPowUniformizer C h₀ ha hw.1 sa N U') (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powMulPowUniformizer C h₀ hb hw.1 sb N U)
    obtain ⟨R, c, -, g, pE, -, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.exists_isModelCenter_isLogRegular_isPrincipalAt L C h₀ hE he h₁ hr hst hw.1 sE se
    exact ⟨R, Or.inr ⟨⟨c.1, g⟩, ⟨c.1, pE⟩⟩, c⟩

end Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
