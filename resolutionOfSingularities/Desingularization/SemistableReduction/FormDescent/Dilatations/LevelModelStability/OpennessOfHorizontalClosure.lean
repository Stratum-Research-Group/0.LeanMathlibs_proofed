import Desingularization.SemistableReduction.ResidueCharP.Dilatations.ValuativeGaussPointCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.CoherentHorizontalClosure
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPowerBound
import Desingularization.SemistableReduction.FormDescent.Dilatations.GaussValuationCharts
import Mathlib
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
universe u

theorem isOpen_of_closureHorizontal {kk : Type u} [Field kk] (g : RankOneBase kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] (hCl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsCoherentClosureOfHorizontal g.vE) : ExistsStableIdealSeeingNearClassOfModelProperties g := by
  intro L A w η J b M Y Js hw hη hne hsst hJ hbI hbS hexp _ hJs _ hJsnc
  rcases Y with ⟨F2, c2, pp2, FP, cP, ppP, hloc2, hX2, hlocP, hXP⟩
  have hB := L.base
  have hV := L.var
  have hI := L.idls
  have hN := L.normalizedBlowupProperties
  have hP := L.ptf
  have hM := L.model
  have hTubeTopology := L.ltop
  have hLK := L.locKeep
  have hModelUp := L.modelUp
  have hCS := L.closeSt
  have hStabBasic := L.stabBasic
  have hSeeCalc := L.seeCalc
  have hSO := L.stableOps
  have hLE := L.locEx
  have hLF := L.localizationProperties
  have hX : IsSeparatedVariety A.variety := A.F.var
  have hπI : IsCoherentIdealSheaf A.variety A.F.π := A.F.idl
  have hηL : η ∈ A.F.normalizedTube := hη.1
  obtain ⟨⟨hξX, hπξ, R0η, hR0η, hcη⟩, hηπ⟩ := hηL
  have hPM : IsCoherentIdealSheaf A.variety (idealPow A.F.π M) := (hI.ops hπI hπI).2.2.1 M
  have hbM : A.IsStableIdeal (idealAdd b (idealPow A.F.π M)) := ((hStabBasic A).2.2.2.2.2.2.2.2.2 b hbI hbS).2 M
  have hpowL : ∀ u ∈ A.F.normalizedTube, idealNorm A.variety (idealPow A.F.π M) u = Real.exp (-(M : ℝ)) := by
    intro u hu
    obtain ⟨⟨-, -, R, hR, hcR⟩, hπu⟩ := hu
    rw [(hP.norm_ops hX hπI hπI ⟨R, hR, hcR⟩).2.2.1 M, hπu, exp_neg_one_pow]
  have hI2 : A.IsStableIdeal (localizationIdeal A J b M) := ((hSO A.K A.j A.F A.c).2 J _ hJ hbM).2.1
  have hvar2 := hN.var hX hI2.1.1
  have hW2 : IsSeparatedVariety (normalizedBlowup A.variety (localizationIdeal A J b M)) := hvar2.1
  have hW2X : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (normalizedBlowup A.variety (localizationIdeal A J b M)) A.variety := hvar2.2.1.1
  have hprf : ∀ R ∈ normalizedBlowup A.variety (localizationIdeal A J b M), (∃ a, a ≠ 0 ∧ pullback A.variety J R = span R {a}) ∧
      (∃ a, a ≠ 0 ∧ pullback A.variety (idealAdd b (idealPow A.F.π M)) R = span R {a}) := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hW2X R hR
    exact pullback_principal_of_principal_idealMul hB hI hV hX hJ.1.1 hbM.1.1 (isLocalSubalgebra_of_mem hB hV hW2 hR) hR₀ hd (hvar2.2.2.1 R hR)
  set V : ModelSpace g.vE A.K := {R ∈ normalizedBlowup A.variety (localizationIdeal A J b M) | pullback A.variety (idealPow A.F.π M) R ⊆ pullback A.variety b R} with hVdef
  obtain ⟨hJb, -, hnblV⟩ := hCS (withFrame A F2 c2 pp2) FP cP hlocP Js hJs
  obtain ⟨⟨I3, hI3, heq3⟩, -⟩ := hModelUp A (localizationIdeal A J b M) F2 c2 hloc2 hX2 _ hJb
  refine ⟨I3, hI3, fun w' hw' => ?_⟩
  have hvar3 := hN.var hX hI3.1.1
  have hmod3 : A.F.IsAdmissibleBlowup (normalizedBlowup A.variety I3) := ⟨I3, hI3.1, rfl⟩
  have hξW3 : η.R ∈ normalizedBlowup A.variety I3 := (((hM.var hmod3).2.2.2.2.2 η.R).2 ⟨hξX, hπξ⟩).1
  obtain ⟨F3, c3, hX3, hloc3, pp3⟩ := hLE A I3 (normalizedBlowup A.variety I3) hI3 (isOpenSubspace_self hV hvar3.1) ⟨η.R, hξW3⟩
    (hvar3.2.2.2 A.F.G A.F.inv hI3.1.2.1)
  have hξF3 : η.R ∈ F3.X := by rw [hX3]; exact hξW3
  have hmod3' : A.F.IsAdmissibleBlowup F3.X := ⟨I3, hI3.1, hX3⟩
  have hπU : IsUnitIn η.R (algebraMap g.Eb A.K A.F.ϖ) := by
    have h1 := hπξ
    rw [A.F.const η.R hξX] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    have e : (a : A.K) * algebraMap g.Eb A.K A.F.ϖ = 1 := by rw [← ha, Subalgebra.smul_def, smul_eq_mul]
    refine ⟨idealSheaf_subset hI hV hX hπI hξX (by rw [A.F.const η.R hξX]; exact Submodule.subset_span rfl), right_ne_zero_of_mul_eq_one e, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e]
    exact a.2
  have hclI : IsCoherentIdealSheaf F3.X (closureIdeal η.R) := hCl A.K F3.X η.R F3.var hξF3 hne ⟨A.F.ϖ, A.F.nrm, hπU⟩
  have hsst3 : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable c3 (closureIdeal η.R) := (hLK A I3 F3 c3 pp3 hloc3).2.2.2.2.2.1 η.R hξX hξF3 hsst
  have hNn : (withFrame A F3 c3 pp3).IsStableIdeal (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) :=
    ((hStabBasic (withFrame A F3 c3 pp3)).2.2.2.2.2.2.2.2.2 (closureIdeal η.R) hclI hsst3).2 1
  have hNnI : IsCoherentIdealSheaf F3.X (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) := hNn.1.1
  have hNeq := (hModelUp A I3 F3 c3 hloc3 hX3 _ hNn).2
  have hF3X : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver F3.X A.variety := by rw [hX3]; exact hvar3.2.1.1
  have hπ3 : IsCoherentIdealSheaf F3.X F3.π := F3.idl
  have hNη : idealNorm F3.X (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) η < 1 := by
    obtain ⟨R, ⟨hR, hcR⟩, -⟩ := hM.centre hmod3' hη.1.1
    rw [(hP.norm_ops F3.var hclI ((hI.ops hπ3 hπ3).2.2.1 1) ⟨R, hR, hcR⟩).2.1,
      (hP.norm_ops F3.var hπ3 hπ3 ⟨R, hR, hcR⟩).2.2.1 1, pow_one,
      idealNorm_congr (fun R hR => hloc3.π_eq R hR) η, hP.norm_pull hX F3.var hF3X hπI ⟨R, hR, hcR⟩, hηπ]
    have h0 : idealNorm F3.X (closureIdeal η.R) η ≤ 0 := by
      apply idealNorm_le le_rfl
      intro R' hR' hc' f hf
      have := hf.2 hc'.1
      exact le_of_eq ((η.supp f this.1).2 this.2)
    have : Real.exp (-1) < 1 := by simp
    exact max_lt (by linarith) this
  have hmodX : A.F.IsAdmissibleBlowup A.variety := (hM.self A.F).1
  obtain ⟨U1, hU1o, hU1⟩ := (@continuousOn_iff' _ _ A.F.normTopology _ _ _).1 (hTubeTopology.cont hmodX hbM.1.1)
    (Set.Ioi (Real.exp (-(M : ℝ)))) isOpen_Ioi
  obtain ⟨U2, hU2o, hU2⟩ := (@continuousOn_iff' _ _ A.F.normTopology _ _ _).1 (hTubeTopology.cont hmod3' hNnI)
    (Set.Iio 1) isOpen_Iio
  refine ⟨U1 ∩ U2, @IsOpen.inter _ A.F.normTopology _ _ hU1o hU2o, ⟨?_, ?_⟩, ?_⟩
  · have : w' ∈ idealNorm A.variety (idealAdd b (idealPow A.F.π M)) ⁻¹' Set.Ioi (Real.exp (-(M : ℝ))) ∩ A.F.normalizedTube := by
      refine ⟨?_, hw'.1⟩
      show Real.exp (-(M : ℝ)) < A.idealNorm (idealAdd b (idealPow A.F.π M)) w'
      rw [hw'.2 _ hbM, ← hη.2 _ hbM]
      exact hexp
    rw [hU1] at this; exact this.1
  · have : w' ∈ idealNorm F3.X (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) ⁻¹' Set.Iio 1 ∩ A.F.normalizedTube := by
      refine ⟨?_, hw'.1⟩
      show idealNorm F3.X (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) w' < 1
      rw [hNeq w hw w' hw', ← hNeq w hw η hη]
      exact hNη
    rw [hU2] at this; exact this.1
  rintro u ⟨⟨hu1, hu2⟩, huL⟩
  have hv1 : Real.exp (-(M : ℝ)) < idealNorm A.variety (idealAdd b (idealPow A.F.π M)) u := by
    have : u ∈ U1 ∩ A.F.normalizedTube := ⟨hu1, huL⟩
    rw [← hU1] at this; exact this.1
  have hv2 : idealNorm F3.X (idealAdd (closureIdeal η.R) (idealPow F3.π 1)) u < 1 := by
    have : u ∈ U2 ∩ A.F.normalizedTube := ⟨hu2, huL⟩
    rw [← hU2] at this; exact this.1
  obtain ⟨R3, ⟨hCentreMem, hc3⟩, -⟩ := hM.centre hmod3' huL.1
  have hR3A : R3 ∈ normalizedBlowup A.variety I3 := by rw [← hX3]; exact hCentreMem
  have hR3' : R3 ∈ normalizedBlowup F2.X (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.extendFrom FP.X (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureIdeal Js)) := by rw [← heq3]; exact hR3A
  have hR3c := hR3'
  obtain ⟨R2, hR2F, -, -, -, -, -, -, hd32⟩ := hR3c
  have hR2W : R2 ∈ normalizedBlowup A.variety (localizationIdeal A J b M) := hX2 ▸ hR2F
  have hc2 := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.hasCenter_of_dominates hc3 hd32
  have hR2V : R2 ∈ V := ⟨hR2W, pullback_idealPow_subset_of_idealNorm_lt hB hI hV hP hX hW2 hW2X hbI hπI (fun R hR => (hprf R hR).2)
    hR2W hc2 (by rw [hpowL u huL]; exact hv1)⟩
  have hR2P : R2 ∈ FP.X := by rw [hXP]; exact hR2V
  have hle : R3 ≤ η.R := by
    by_contra hn
    have h1 : (1 : A.K) ∈ idealAdd (closureIdeal η.R) (idealPow F3.π 1) R3 :=
      Submodule.subset_span (Or.inl ⟨R3.one_mem, fun h => absurd h hn⟩)
    have := ((hP.norm_ops F3.var hNnI hNnI ⟨R3, hCentreMem, hc3⟩).2.2.2.2.2.2 R3 hCentreMem hc3).2 h1
    linarith
  have hR3P : R3 ∈ normalizedBlowup FP.X Js := by
    rw [hnblV]; exact ⟨hR3', R2, hR2P, hd32⟩
  have hsnc3 := hJsnc R3 hR3P hle
  have hloc3R : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R3 := hP.cen_loc hc3
  have e3 : pullback FP.X FP.π R3 = A.boundaryIdeal R3 := by
    rw [((hLF (withFrame A F2 c2 pp2) Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal FP cP hlocP).2.2.2.1 R3 hloc3R ⟨R2, hR2P, hd32⟩).1]
    exact ((hLF A (localizationIdeal A J b M) F2 c2 hloc2).2.2.2.1 R3 hloc3R ⟨R2, hR2F, hd32⟩).1
  have hgood : HasLogCoordinates A.boundaryIdeal R3 := by
    obtain ⟨C⟩ := hsnc3
    exact ⟨(e3 ▸ C : LogCoordinates R3 (A.boundaryIdeal R3))⟩
  obtain ⟨R0, hR0, hd20⟩ := hW2X R2 hR2W
  obtain ⟨a, -, ha⟩ := (hprf R2 hR2W).1
  have hpJ : IsPrincipalAt (pullback A.variety J) R3 := by
    refine ⟨a, ?_⟩
    calc pullback A.variety J R3 = span R3 (J R0) := hI.pull_at hX hR0 hloc3R (dominates_trans hd32 hd20)
      _ = span R3 (span R2 (J R0)) := (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.span_span_of_le hd32.1 _).symm
      _ = span R3 (span R2 {a}) := by
        rw [← hI.pull_at hX hR0 (isLocalSubalgebra_of_mem hB hV hW2 hR2W) hd20, ha]
      _ = span R3 {a} := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.span_span_of_le hd32.1 _
  exact (hSeeCalc A u huL I3 I3 J hI3 hI3 hJ).2.2.2.1 R3 ⟨hR3A, hc3⟩ hgood hpJ

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
