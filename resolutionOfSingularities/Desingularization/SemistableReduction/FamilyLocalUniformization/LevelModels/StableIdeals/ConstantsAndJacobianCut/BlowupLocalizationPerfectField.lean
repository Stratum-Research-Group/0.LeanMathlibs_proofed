import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.GaussValuationCharts
import Desingularization.SemistableReduction.LevelModels.StableIdeals.ConstantsAndJacobianCut.IdealNormPowerBound
open scoped BigOperators NNReal
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport
universe u

theorem existsBlowupLocalization_of_perfectBaseField {kk : Type u} [Field kk] (g : Desingularization.SemistableReduction.LevelSubrings.ValuedGround kk) [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsBlowupLocalizationOfChartLocalizationPremises g := by
  intro L A m c w η J b hcod hsm _ hη hne hsst hJ hbI hbS hbξ hcut
  have hB := L.base
  have hV := L.var
  have hI := L.idls
  have hN := L.normalizedBlowup
  have hP := L.ptf
  have hM := L.model
  have hLK := L.locKeep
  have hStabBasic := L.stabBasic
  have hSO := L.stableOps
  have hLE := L.locEx
  have hX : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety A.variety := A.F.var
  have hπI : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety A.F.π := A.F.idl
  have hηL : η ∈ A.F.normalizedTube := hη.1
  obtain ⟨⟨hξX, hπξ, R0η, hR0η, hcη⟩, hηπ⟩ := hηL
  have hlocξ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra η.R := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isLocalSubalgebra_of_mem hB hV hX hξX
  have hbgen : b η.R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span η.R (b R0η) := hI.gen hX hbI hR0η hξX hcη.1
  obtain ⟨f, hfb, hfu⟩ :=
    Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.exists_isUnitIn_of_one_mem_span hB hlocξ ((Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.idealSheaf_subset hI hV hX hbI hR0η).trans hcη.1) (hbgen ▸ hbξ)
  have hfpos : 0 < η.v f := by
    have h2 : η.v f ≠ 0 := fun h0 => ((η.supp f hfu.1).1 h0) hfu
    exact lt_of_le_of_ne (η.nonneg f) (Ne.symm h2)
  obtain ⟨M, hMf⟩ := exists_nat_gt (-Real.log (η.v f))
  have hexpM : Real.exp (-(M : ℝ)) < η.v f := by
    calc Real.exp (-(M : ℝ)) < Real.exp (Real.log (η.v f)) := Real.exp_lt_exp.2 (by linarith)
      _ = η.v f := Real.exp_log hfpos
  have hPM : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) := (hI.ops hπI hπI).2.2.1 M
  have hbM : A.IsStableIdeal (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) := ((hStabBasic A).2.2.2.2.2.2.2.2.2 b hbI hbS).2 M
  have hbinv : A.F.G.IsHomogeneousIdeal A.variety b := ((hStabBasic A).2.2.2.2.2.2.2.2.2 b hbI hbS).1
  have hbMη : Real.exp (-(M : ℝ)) < Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealNorm A.variety (Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions.idealAdd b (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M)) η := by
    rw [(hP.norm_ops hX hbI hPM ⟨R0η, hR0η, hcη⟩).2.1]
    have := Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.le_idealNorm hR0η hcη (fun R hR => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.idealSheaf_subset hI hV hX hbI hR) hfb
    exact lt_of_lt_of_le hexpM (this.trans (le_max_left _ _))
  have hI2 : A.IsStableIdeal (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) := ((hSO A.K A.j A.F A.c).2 J _ hJ hbM).2.1
  have hvar2 := hN.var hX hI2.1.1
  have hW2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)) := hvar2.1
  have hW2X : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsOver (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)) A.variety := hvar2.2.1.1
  have hW2inv : A.F.G.IsCoveredByHomogeneousCharts (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)) :=
    hvar2.2.2.2 A.F.G A.F.inv hI2.1.2.1
  have hmod2 : A.F.IsAdmissibleBlowup (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)) := ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M, hI2.1, rfl⟩
  have hmv2 := (hM.var hmod2).2.2.2.2.2
  have hξW2 : η.R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) := ((hmv2 η.R).2 ⟨hξX, hπξ⟩).1
  have hpPM := hI.pull_idl hX (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hW2) hW2X hPM
  have hpb := hI.pull_idl hX (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hW2) hW2X hbI
  have hVo := hI.le_open (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hW2) hpPM.1 hpb.1
  set V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE A.K :=
    {R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) | pullback A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) R ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety b R} with hVdef
  have hPMinv : A.F.G.IsHomogeneousIdeal A.variety (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.idealPow A.F.π M) :=
    (hI.ops_inv hπI A.F.πinv A.F.πinv).2.2.1 M
  have hVinv : A.F.G.IsCoveredByHomogeneousCharts V :=
    hVo.2 A.F.G hW2inv (hpPM.2.2 A.F.G A.F.inv hW2inv hPMinv)
      (hpb.2.2 A.F.G A.F.inv hW2inv hbinv)
  have hξV : η.R ∈ V := by
    refine ⟨hξW2, ?_⟩
    rw [hI.pull_self hX hPM hξX, hI.pull_self hX hbI hξX]
    exact (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.idealSheaf_subset hI hV hX hPM hξX).trans (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.subset_idealSheaf_of_one_mem hI hV hX hbI hξX hbξ)
  obtain ⟨F2, c2, hX2, hloc2, pp2⟩ :=
    hLE A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup A.variety (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M)) hI2 (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isOpenSubspace_self hV hW2) ⟨η.R, hξW2⟩ hW2inv
  have h2one : (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F2 c2 pp2).IsStableIdeal Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal := by
    have := ((hSO A.K A.j F2 c2).2 F2.π F2.π (hSO A.K A.j F2 c2).1
      (hSO A.K A.j F2 c2).1).2.2 0
    rwa [Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.idealPow_zero] at this
  have hVo2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace V (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F2 c2 pp2).variety Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal) := by
    refine ⟨fun R hR => ?_, hVo.1.2⟩
    have hRF : R ∈ F2.X := hX2 ▸ hR.1
    exact (hN.of_princ F2.var h2one.1.1 hRF).2 (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.isPrincipalAt_oneIdeal R)
  have hVinv2 : (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F2 c2 pp2).F.G.IsCoveredByHomogeneousCharts V := by
    show F2.G.IsCoveredByHomogeneousCharts V
    rw [hloc2.G_eq]; exact hVinv
  obtain ⟨FP, cP, hXP, hlocP, ppP⟩ :=
    hLE (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F2 c2 pp2) Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal V h2one hVo2 ⟨η.R, hξV⟩ hVinv2
  have hπP : ∀ R ∈ V, FP.π R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback A.variety A.F.π R := by
    intro R hR
    have hRF : R ∈ F2.X := hX2 ▸ hR.1
    rw [hlocP.π_eq R (hXP ▸ hR)]
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.pullback F2.X F2.π R = _
    rw [Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.pullback_eq_of_mem hI F2.var F2.idl hRF, hloc2.π_eq R hRF]
  have hLK2 := hLK A (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.centerIdeal A J b M) F2 c2 pp2 hloc2
  have hLKP := hLK (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.withFrame A F2 c2 pp2) Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.oneIdeal FP cP ppP hlocP
  have hξF2 : η.R ∈ F2.X := by rw [hX2]; exact hξW2
  have hξFP : η.R ∈ FP.X := by rw [hXP]; exact hξV
  have hsstP : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.IsStrictlyStable cP (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal η.R) :=
    hLKP.2.2.2.2.2.1 η.R hξF2 hξFP (hLK2.2.2.2.2.2.1 η.R hξX hξF2 hsst)
  have hcodP := (hLKP.1 m 0 (hLK2.1 m 0 hcod hsm).1 (hLK2.1 m 0 hcod hsm).2)
  refine ⟨M, ⟨F2, c2, pp2, FP, cP, ppP, hloc2, hX2, hlocP, hXP⟩, hbMη, hξFP, ?_, hsstP,
    ⟨(hSO A.K A.j FP cP).1, ppP⟩, ?_, hcodP.1, hcodP.2⟩
  · show (1 : A.K) ∈ FP.π η.R
    rw [hπP η.R hξV, hI.pull_self hX hπI hξX]; exact hπξ
  · intro R hR hle h1
    have hRV : R ∈ V := hXP ▸ hR
    have h1' : (1 : A.K) ∈ FP.π R := h1
    rw [hπP R hRV] at h1'
    obtain ⟨hRX, h1π⟩ := (hmv2 R).1 ⟨hRV.1, h1'⟩
    have h1b : (1 : A.K) ∈ b R := by
      have := hRV.2 (by rw [hI.pull_self hX hPM hRX]; exact Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ChartsWhenGaussPointHasSupport.one_mem_idealPow h1π M)
      rwa [hI.pull_self hX hbI hRX] at this
    have he : FP.π R = A.F.π R := by rw [hπP R hRV, hI.pull_self hX hπI hRX]
    show Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates FP.π η.R R 0 c
    unfold Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.ClosureCutOutByCoordinates
    rw [he]
    exact hcut R hRX hle h1π h1b

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
