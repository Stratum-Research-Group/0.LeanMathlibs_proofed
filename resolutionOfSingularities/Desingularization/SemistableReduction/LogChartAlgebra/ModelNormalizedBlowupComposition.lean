import Desingularization.SemistableReduction.LogChartAlgebra.ModelCoherentIdeals
namespace Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Submodule

universe u

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem idealNorm_congr {W : Desingularization.LogRegularModels.Model k K} {I J : Desingularization.LogRegularModels.IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : Desingularization.LogRegularModels.SeminormPoint k K) :
    Desingularization.LogRegularModels.idealNorm W I w = Desingularization.LogRegularModels.idealNorm W J w := by
  unfold Desingularization.LogRegularModels.idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩
    exact ⟨R, hR, c, f, by rw [h R hR]; exact hf, rfl⟩

theorem isQuasiCoherent_normalizedBlowup_pull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupProperties k) {J J' : Desingularization.LogRegularModels.IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J') : F.IsAdmissibleIdeal (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.pullback F.X J') :=
  pullbackIsQuasiCoherent_of_normalizedBlowupProperties hB hV hI hN hN2 K j F (Desingularization.LogRegularModels.normalizedBlowup F.X J) (Desingularization.LogRegularModels.normalizedBlowup F.X J) J' ⟨J, hJ, rfl⟩
    (isOpenSubspace_self (isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ).1) hJ'

theorem blowupComposition_of_normalizedBlowupComp (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupProperties k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) : BlowupComposition k := by
  intro K _ _ j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.var hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isQuasiCoherent_normalizedBlowup_pull hB hV hI hN hN2 hJ hJ
  have hPow := (isQuasiCoherent_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self v1) hP hP).2.2.1 d0
  have hM := (isQuasiCoherent_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self v1) hPow hJ').1
  obtain ⟨a, -, c, d⟩ := hCG F.var v1 hM.1
  have hc := c F.π F.idl hM.2.2
  refine ⟨_, d0, ⟨a, d F.G F.inv v2 hM.2.1, fun R hR => ?_⟩, e2, fun w hw => ?_⟩
  · rw [hI.pull_self F.var F.idl hR]
    exact hc R hR
  · rw [← te] at hw
    have cY := hw.2.2
    rw [← hPt.norm_pull F.var v1 md.1 a cY, idealNorm_congr e1,
      (hPt.norm_ops v1 hPow.1 hJ'.1 cY).1, (hPt.norm_ops v1 hP.1 hP.1 cY).2.2.1 d0,
      hPt.norm_pull F.var v1 md.1 hJ.1 cY]

theorem isModel_normalizedBlowup (bb : BlowupComposition k) {W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hW : F.IsNormalizedBlowupModel W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb K j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_common_isProperBirational (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupProperties k) {W W' : Desingularization.LogRegularModels.Model k K} (hW : F.IsNormalizedBlowupModel W) (hW' : F.IsNormalizedBlowupModel W') :
    ∃ W'', F.IsNormalizedBlowupModel W'' ∧ IsProperBirational W'' W ∧ IsProperBirational W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isQuasiCoherent_mul_add_pow_integralClosure_radical hI hIc hII (isOpenSubspace_self F.var) hJ hJ').1
  refine ⟨Desingularization.LogRegularModels.normalizedBlowup F.X (mulIdeal J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · rw [(hN2.mul F.var hJ.1 hJ'.1).1]
    exact (hN.var (isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ).1 (isQuasiCoherent_normalizedBlowup_pull hB hV hI hN hN2 hJ hJ').1).2.1
  · rw [(hN2.mul F.var hJ.1 hJ'.1).2, (hN2.mul F.var hJ'.1 hJ.1).1]
    exact (hN.var (isNormalVariety_normalizedBlowup_variety hB hV hI hN hN2 hJ').1 (isQuasiCoherent_normalizedBlowup_pull hB hV hI hN hN2 hJ' hJ).1).2.1

end Desingularization.SemistableReduction.BirationalAlgebra.NormalizedBlowupModelProperties
