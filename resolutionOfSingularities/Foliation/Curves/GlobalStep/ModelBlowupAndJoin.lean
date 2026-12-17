import Foliation.Curves.GlobalStep.ModelIdealOperations

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Compat.Patching Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Submodule GlobalStep
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : GradedVarietyWithBoundary k K j}

theorem inorm_congr_of_eq_on {W : Model k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, c, f, hf, rfl⟩; exact ⟨R, hR, c, f, by rw [← h R hR]; exact hf, rfl⟩
  · rintro ⟨R, hR, c, f, hf, rfl⟩; exact ⟨R, hR, c, f, by rw [h R hR]; exact hf, rfl⟩

theorem isAdmissibleIdeal_nbl_pull (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hN2 : NormalizedBlowupHypotheses k) {J J' : IdealSheaf k K}
    (hJ : F.IsAdmissibleIdeal F.space J) (hJ' : F.IsAdmissibleIdeal F.space J') : F.IsAdmissibleIdeal (normalizedBlowup F.space J) (pullback F.space J') :=
  pullbackIsAdmissible_of_normalizedBlowupHypotheses hB hV hI hN hN2 K j F (normalizedBlowup F.space J) (normalizedBlowup F.space J) J' ⟨J, hJ, rfl⟩
    (isOpenIn_self_of_isVariety' (nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ).1) hJ'

theorem blowupOfBlowupIsBlowup_of_blowCore (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupHypotheses k) (hPt : SeminormPointProperties k) (hCG : ClosureExtensionProperties k) (hBC : NormalizedBlowupComp k) : BlowupOfBlowupIsBlowup k := by
  intro K _ _ j F J J' hJ hJ'
  obtain ⟨v1, v2, md, -, te, -⟩ := nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ
  obtain ⟨d0, hd⟩ := hBC F.isVariety hJ.1 hJ'.1
  obtain ⟨e1, e2⟩ := hd d0 le_rfl
  have hP := isAdmissibleIdeal_nbl_pull hB hV hI hN hN2 hJ hJ
  have hPow := (isAdmissibleIdeal_closed_under_operations hI hIc hII (isOpenIn_self_of_isVariety' v1) hP hP).2.2.1 d0
  have hM := (isAdmissibleIdeal_closed_under_operations hI hIc hII (isOpenIn_self_of_isVariety' v1) hPow hJ').1
  obtain ⟨a, -, c, d⟩ := hCG F.isVariety v1 hM.1
  have cπ := c F.π F.isCoherentIdeal_boundaryIdeal hM.2.2
  refine ⟨_, d0, ⟨a, d F.grading F.grading_isCoveredByInvariantCharts v2 hM.2.1, fun R hR => ?_⟩, e2, fun w hw => ?_⟩
  · rw [hI.pull_self F.isVariety F.isCoherentIdeal_boundaryIdeal hR]; exact cπ R hR
  · rw [← te] at hw
    have cY := hw.2.2
    rw [show Desingularization.LogRegularModels.normalizedBlowup F.space J = normalizedBlowup F.space J from rfl] at e1
    rw [← hPt.norm_pull F.isVariety v1 md.1 a cY, inorm_congr_of_eq_on e1,
      (hPt.norm_ops v1 hPow.1 hJ'.1 cY).1, (hPt.norm_ops v1 hP.1 hP.1 cY).2.2.1 d0,
      hPt.norm_pull F.isVariety v1 md.1 hJ.1 cY]

theorem isModel_nbl_of_isAdmissibleIdeal (bb : BlowupOfBlowupIsBlowup k) {W : Model k K} {J : IdealSheaf k K} (hW : F.IsModel W) (hJ : F.IsAdmissibleIdeal W J) :
    F.IsModel (normalizedBlowup W J) := by
  obtain ⟨J0, hJ0, rfl⟩ := hW
  obtain ⟨J'', d, q, e, -⟩ := bb K j F J0 J hJ0 hJ
  exact ⟨J'', q, e.symm⟩

theorem exists_isModel_modif_both (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hIc : IntegralClosureProperties k) (hII : IntegralClosureInvariant k) (hN : NormalizedBlowupChartDescription k)
    (hN2 : NormalizedBlowupHypotheses k) {W W' : Model k K} (hW : F.IsModel W) (hW' : F.IsModel W') :
    ∃ W'', F.IsModel W'' ∧ IsProperBirational W'' W ∧ IsProperBirational W'' W' := by
  obtain ⟨J, hJ, rfl⟩ := hW
  obtain ⟨J', hJ', rfl⟩ := hW'
  have hm := (isAdmissibleIdeal_closed_under_operations hI hIc hII (isOpenIn_self_of_isVariety' F.isVariety) hJ hJ').1
  refine ⟨normalizedBlowup F.space (mulIdeal J J'), ⟨_, hm, rfl⟩, ?_, ?_⟩
  · show IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup F.space (mulIdeal J J')) _
    rw [(hN2.mul F.isVariety hJ.1 hJ'.1).1]
    exact (hN.var (nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ).1 (isAdmissibleIdeal_nbl_pull hB hV hI hN hN2 hJ hJ').1).2.1
  · show IsProperBirational (Desingularization.LogRegularModels.normalizedBlowup F.space (mulIdeal J J')) _
    rw [(hN2.mul F.isVariety hJ.1 hJ'.1).2, (hN2.mul F.isVariety hJ'.1 hJ.1).1]
    exact (hN.var (nbl_of_isAdmissibleIdeal_isVariety_modif_tube_eq hB hV hI hN hN2 hJ').1 (isAdmissibleIdeal_nbl_pull hB hV hI hN hN2 hJ' hJ).1).2.1

end Foliation.Curves.GlobalStep
