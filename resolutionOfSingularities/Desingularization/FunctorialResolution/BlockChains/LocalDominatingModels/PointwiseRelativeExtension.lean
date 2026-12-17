import Desingularization.SemistableReduction.LocalDominatingModels.PointwiseRelativeExtension
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.MutualBoundsOfLocalizations
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

open Desingularization.SemistableReduction.Cubes.ModelTaylorBounds in
theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.pointwiseRelativeExtensionOfUniform (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseRelativeExtensionOfUniform k := by
  intro A m hcod hER J a b I₀ x' x hJ ha hb h₀ hx
  have st := (C.see.st A).2.2
  have hX1 : Real.exp x' < Real.exp ((x' + x) / 2) := Real.exp_lt_exp.2 (by linarith)
  obtain ⟨N, U, U', n₁, n₂⟩ :=
    exists_nat_pow_exp_neg_one_pow_between (Real.exp_pos ((x' + x) / 2)) (Real.exp_lt_exp.2 (show (x' + x) / 2 < x by linarith))
  have ha' := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer L.resolutionHypotheses_of_logRegularChartProperties A.c ha N U'
  have hb' := _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.isStable_powMulPowUniformizer L.resolutionHypotheses_of_logRegularChartProperties A.c hb N U
  have he := (st _ _ ha' hb').2.1
  have hE := (st _ _ hJ (st _ _ ha hb).1).1
  obtain ⟨s₁, h₁, hr, hst⟩ := C.see.step A I₀ _ h₀ (st _ _ hE he).1
  have h₂ := (st _ _ h₁ he).1
  have pe : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))),
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) R :=
    fun R hR => ((C.cn.pr_mul h₂.1 h₁.1 he.1 hR).1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.isPrincipalAt_pullback_of_mem_normalizedBlowup L h₂.1 hR)).2
  have lo : ∀ w ∈ A.F.link, A.idealNorm a w ≤ Real.exp ((x' + x) / 2) * A.idealNorm b w →
      A.idealNorm (powMulPowUniformizer A.F a N U') w < A.idealNorm (powMulPowUniformizer A.F b N U) w := fun w hw h => by
    rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L ha.1.1 hw, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L hb.1.1 hw]
    exact pow_mul_exp_neg_one_pow_lt_of_le_mul (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L hb.1 hw.1) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L ha.1 hw.1).le (Real.exp_pos _) n₁ h
  obtain ⟨o1, i1, t1⟩ := C.cn.opens h₂.1 ha'.1 hb'.1
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) |
      pullback A.space (powMulPowUniformizer A.F b N U) R ⊆ Desingularization.LogRegularModels.pullback A.space (powMulPowUniformizer A.F a N U') R} (by simp)
  obtain ⟨oG, iG, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) | IsLogRegular (Desingularization.LogRegularModels.pullback A.space A.F.π) R} (by simp)
  obtain ⟨oP, iP, -⟩ := C.cn.opens h₂.1 hE.1 hE.1
    {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U))) |
      IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (mulIdeal J (mulIdeal a b))) R} (by simp)
  obtain ⟨⟨o2, i2⟩, -⟩ := C.cn.inter h₂.1 oG iG oP iP
  obtain ⟨-, oV, iV⟩ := C.cn.inter h₂.1 o1 i1 o2 i2
  obtain ⟨F', c', hX, hl, pp⟩ := Fm.locEx A _ (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.localizingOpen A (mulIdeal s₁ (addIdeal (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U)))
    (mulIdeal J (mulIdeal a b)) (powMulPowUniformizer A.F a N U') (powMulPowUniformizer A.F b N U)) h₂ oV ⟨⊤, Or.inl t1⟩ iV
  obtain ⟨lf1, -, lf3, -, lf5, lf6, lf7⟩ := Fm.localizationProperties A _ F' c' hl
  let B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k := ⟨A.K, A.j, F', c', pp⟩
  have hn : B.effectiveDim = A.effectiveDim := by
    show F'.G.effectiveDim.toNat = A.F.G.effectiveDim.toNat
    rw [hl.G_eq]
  have hcB : B.CodimLE m := lf5 m hcod
  have eru : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.ExistsIdealSeeingOnRegion F' c' := hER B hn hcB
  obtain ⟨I', hI', seeAll, near⟩ := eru (Desingularization.LogRegularModels.pullback A.space J) (Desingularization.LogRegularModels.pullback A.space a) (Desingularization.LogRegularModels.pullback A.space b) (fun R => (R : Set A.K))
    (Real.exp x') (Real.exp ((x' + x) / 2)) ((lf6 J hJ.1).2.1 hJ) ((lf6 a ha.1).2.1 ha) ((lf6 b hb.1).2.1 hb)
    (C.see.st B).1 (Real.exp_pos _) hX1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.hasNeighborhoodOnLink_modelBoundsTaylorNorm_of_isFrameLocalization L C Fm.localizationProperties hJ ha hb ha' hb' h₂ pe hl pp hX lo)
  obtain ⟨I, d, hI, hext⟩ := lf7 I' hI'
  refine ⟨I, hI, fun w hw hyp => ?_⟩
  obtain ⟨R, hRV, cR⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.exists_mem_localizingOpen_isModelCenter L C hJ ha hb h₀ h₁ hr hst n₂ hw hyp
  have hwT : w ∈ F'.tube F'.X := lf1 ▸ ⟨hw.1.1, hw.1.2.1, R, hX ▸ hRV, cR.2⟩
  have hwL : w ∈ F'.link := lf3 ▸ ⟨hw, hwT⟩
  refine ⟨(_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_iff_of_isFrameLocalization L Fm.localizationProperties hl hwT (hext w hwT).2 hJ.1).1 (seeAll w hwL), fun hle => ?_⟩
  have pa := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L ha.1 hw.1
  have pb := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_pos L hb.1 hw.1
  have hle' := (log_sub_log_le_iff_le_exp_mul pa pb).1 hle
  obtain ⟨Nn, -, hwN, hall⟩ := near w hwL (by
    rw [((lf6 a ha.1).2.2 w hwT).1, ((lf6 b hb.1).2.2 w hwT).1]; exact hle')
  have peq := hall w ⟨hwN, hwL⟩
  have lt0 := lo w hw (hle'.trans (mul_le_mul_of_nonneg_right hX1.le pb.le))
  rw [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L ha.1.1 hw, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.idealNorm_powMulPowUniformizer L hb.1.1 hw] at lt0
  obtain ⟨sJ, sa, sb⟩ := hyp ((log_sub_log_le_iff_le_exp_mul pa pb).2 (lt_mul_of_pow_mul_exp_neg_one_pow_lt pb (Real.exp_pos x) n₂ lt0).le)
  have o := C.see.ops A I₀
  have sE : A.ModelBoundsTaylorNorm I₀ (mulIdeal J (mulIdeal a b)) w :=
    ((o J _ h₀.1 hJ.1 (st _ _ ha hb).1.1 w hw.1).1).2 ⟨sJ, ((o a b h₀.1 ha.1 hb.1 w hw.1).1).2 ⟨sa, sb⟩⟩
  have se := (o _ _ h₀.1 ha'.1 hb'.1 w hw.1).2.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powMulPowUniformizer C h₀ ha hw.1 sa N U') (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_powMulPowUniformizer C h₀ hb hw.1 sb N U)
  obtain ⟨R₁, c₂, c₁, g, -, -, eq₀⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.exists_isModelCenter_isLogRegular_isPrincipalAt L C h₀ hE he h₁ hr hst hw.1 sE se
  have hR₁ : R₁ ∈ F'.X := by
    rw [← (C.cn.ex h₂.1 hw.1).unique cR c₂, hX]; exact hRV
  exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.boundsMutually_of_isFrameLocalization L C Fm.localizationProperties h₀ h₁ he hI hl pp hI' hext hwL c₂ c₁ g hR₁ eq₀ se peq

end Desingularization.SemistableReduction.Cubes
