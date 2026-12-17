import Desingularization.SemistableReduction.SncBlowups.ChartsOfGaussPointSupport
import Desingularization.FunctorialResolution.BlockChains.SncBlowups.UnitRadiusSncOfLocalization
namespace Desingularization.SemistableReduction.SingularLocusIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.SingularLocusIdeals.ChartsOfGaussPointSupport
universe u

theorem _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.chartsOfGaussPointSupport_of_logResolution {k : Type u} [Field k] [Desingularization.PerfectBaseField k] (hB : BirationalAlgebra.SubalgebraSpectrumProperties k) (hV : BirationalAlgebra.NormalVarietyProperties k)
    (hI : BirationalAlgebra.CoherentIdealProperties k) (hN : BirationalAlgebra.NormalizedBlowupChartDescription k) (hN2 : BirationalAlgebra.NormalizedBlowupProperties k) (hP : BirationalAlgebra.SeminormPointProperties k) (hM : BirationalAlgebra.NormalizedBlowupModelProperties k) (hTubeTopology : BirationalAlgebra.TubeTopology k)
    (hBad : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableSingularLocusIdeal k) (hLS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsStableIdealSncNearClosure k) (hLK : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.LocalizationPreserves k) (hModelAsFrame : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ModelAsFrame k) (hCS : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.InvariantOpenClosureStable k) (hLR : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ExistsLogResolutionGoodLocus k)
    (hStrictlyStable : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StrictlyStableProperties k) (hPrincipalizationCalculus : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.PrincipalizationCalculus k) (hSO : _root_.Desingularization.FunctorialResolution.BlockChains.GermFamilies.ResolutionHypotheses.IsStableUnderIdealOps k) (hLE : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsLocalization k)
    (hLF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.ChartsOfGaussPointSupport k := by
  intro A m hcod hsm w hw η hη hne hsst J hJ
  have hX : Desingularization.LogRegularModels.IsNormalVariety A.space := A.F.var
  have hπI : Desingularization.LogRegularModels.IsCoherentIdeal A.space A.F.π := A.F.idl
  have hηL : η ∈ A.F.link := hη.1
  obtain ⟨⟨hξX, hπξ, R0η, hR0η, hcη⟩, hηπ⟩ := hηL
  obtain ⟨c, b, hc, hbI, hbS, hbξ, hcut⟩ := hBad A η.R hξX hπξ hne hsst
  have hlocξ : BirationalAlgebra.IsLocalSubalgebra η.R := isLocalSubalgebra_of_mem hB hV hX hξX
  have hbgen : b η.R = Desingularization.LogRegularModels.spanIn η.R (b R0η) := hI.gen hX hbI hR0η hξX hcη.1
  obtain ⟨f, hfb, hfu⟩ := exists_isUnitIn_of_one_mem_spanIn hB hlocξ ((apply_subset_of_isCoherentIdeal hI hV hX hbI hR0η).trans hcη.1) (hbgen ▸ hbξ)
  have hfpos : 0 < η.v f := by
    have h2 : η.v f ≠ 0 := fun h0 => ((η.supp f hfu.1).1 h0) hfu
    exact lt_of_le_of_ne (η.nonneg f) (Ne.symm h2)
  obtain ⟨M, hMf⟩ := exists_nat_gt (-Real.log (η.v f))
  have hexpM : Real.exp (-(M : ℝ)) < η.v f := by
    calc Real.exp (-(M : ℝ)) < Real.exp (Real.log (η.v f)) := Real.exp_lt_exp.2 (by linarith)
      _ = η.v f := Real.exp_log hfpos
  have hPM : Desingularization.LogRegularModels.IsCoherentIdeal A.space (powIdeal A.F.π M) := (hI.ops hπI hπI).2.2.1 M
  have hbM : A.IsStable (addIdeal b (powIdeal A.F.π M)) := ((hStrictlyStable A).2.2.2.2.2.2.2.2.2 b hbI hbS).2 M
  have hbinv : A.F.G.IsInvariantIdeal A.space b := ((hStrictlyStable A).2.2.2.2.2.2.2.2.2 b hbI hbS).1
  have hpowL : ∀ u ∈ A.F.link, Desingularization.LogRegularModels.idealNorm A.space (powIdeal A.F.π M) u = Real.exp (-(M : ℝ)) := by
    intro u hu
    obtain ⟨⟨-, -, R, hR, hcR⟩, hπu⟩ := hu
    rw [(hP.norm_ops hX hπI hπI ⟨R, hR, hcR⟩).2.2.1 M, hπu, exp_neg_one_pow]
  have hbMη : Desingularization.LogRegularModels.idealNorm A.space (powIdeal A.F.π M) η < Desingularization.LogRegularModels.idealNorm A.space (addIdeal b (powIdeal A.F.π M)) η := by
    rw [hpowL η hη.1, (hP.norm_ops hX hbI hPM ⟨R0η, hR0η, hcη⟩).2.1]
    have := le_idealNorm hR0η hcη (fun R hR => apply_subset_of_isCoherentIdeal hI hV hX hbI hR) hfb
    exact lt_of_lt_of_le hexpM (this.trans (le_max_left _ _))
  have hI1 : A.IsStable (mulIdeal J (addIdeal b (powIdeal A.F.π M))) := ((hSO A.K A.j A.F A.c).2 J _ hJ hbM).2.1
  obtain ⟨I2, hI2, hov2, hsnc2, -, -⟩ := hLR A _ hI1
  have hvar2 := hN.var hX hI2.1.1
  have hW2 : Desingularization.LogRegularModels.IsNormalVariety (Desingularization.LogRegularModels.normalizedBlowup A.space I2) := hvar2.1
  have hW2X : BirationalAlgebra.LiesOver (Desingularization.LogRegularModels.normalizedBlowup A.space I2) A.space := hvar2.2.1.1
  have hW2inv : A.F.G.IsCoveredByInvariantCharts (Desingularization.LogRegularModels.normalizedBlowup A.space I2) := hvar2.2.2.2 A.F.G A.F.inv hI2.1.2.1
  have hmod2 : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I2) := ⟨I2, hI2.1, rfl⟩
  have hmv2 := (hM.var hmod2).2.2.2.2.2
  have hξW2 : η.R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I2 := ((hmv2 η.R).2 ⟨hξX, hπξ⟩).1
  have hpr1 : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I2, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (mulIdeal J (addIdeal b (powIdeal A.F.π M)))) R :=
    (hN2.over_iff hX hI1.1.1 (fun R hR => by
      obtain ⟨B, hB1, hB2, -⟩ := hV.pt hW2 hR; exact ⟨B, hB1, hB2⟩) hW2X).2 hov2
  have hprf : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I2, (∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space J R = Desingularization.LogRegularModels.spanIn R {a}) ∧
      (∃ a, a ≠ 0 ∧ Desingularization.LogRegularModels.pullback A.space (addIdeal b (powIdeal A.F.π M)) R = Desingularization.LogRegularModels.spanIn R {a}) := by
    intro R hR
    obtain ⟨R₀, hR₀, hd⟩ := hW2X R hR
    exact exists_pullback_eq_spanIn_of_isPrincipalAt_mul hB hI hV hX hJ.1.1 hbM.1.1 (isLocalSubalgebra_of_mem hB hV hW2 hR) hR₀ hd (hpr1 R hR)
  have hpPM := hI.pull_idl hX (isOpenSubspace_self hV hW2) hW2X hPM
  have hpb := hI.pull_idl hX (isOpenSubspace_self hV hW2) hW2X hbI
  have hVo := hI.le_open (isOpenSubspace_self hV hW2) hpPM.1 hpb.1
  set V : Desingularization.LogRegularModels.Model k A.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I2 | pullback A.space (powIdeal A.F.π M) R ⊆ Desingularization.LogRegularModels.pullback A.space b R} with hVdef
  have hPMinv : A.F.G.IsInvariantIdeal A.space (powIdeal A.F.π M) := (hI.ops_inv hπI A.F.πinv A.F.πinv).2.2.1 M
  have hVinv : A.F.G.IsCoveredByInvariantCharts V := hVo.2 A.F.G hW2inv (hpPM.2.2 A.F.G A.F.inv hW2inv hPMinv)
    (hpb.2.2 A.F.G A.F.inv hW2inv hbinv)
  have hξV : η.R ∈ V := by
    refine ⟨hξW2, ?_⟩
    rw [hI.pull_self hX hPM hξX, hI.pull_self hX hbI hξX]
    exact (apply_subset_of_isCoherentIdeal hI hV hX hPM hξX).trans (self_subset_of_one_mem hI hV hX hbI hξX hbξ)
  obtain ⟨F2, c2, hX2, hloc2, pp2⟩ := hLE A I2 (Desingularization.LogRegularModels.normalizedBlowup A.space I2) hI2 (isOpenSubspace_self hV hW2) ⟨η.R, hξW2⟩ hW2inv
  have hUS := _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.unitRadiusSncOfLocalization_of_existsLocalization hB hV hN hI hLE
  have hus2 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) := hUS.1 A _ I2 F2 c2 pp2 hI1 hloc2 hov2 hsnc2
  have h2one : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2).IsStable BirationalAlgebra.oneIdeal := by
    have := ((hSO A.K A.j F2 c2).2 F2.π F2.π (hSO A.K A.j F2 c2).1 (hSO A.K A.j F2 c2).1).2.2 0
    rwa [pow_zero_eq_oneIdeal] at this
  have hVo2 : Desingularization.LogRegularModels.IsOpenSubspace V (Desingularization.LogRegularModels.normalizedBlowup (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2).space BirationalAlgebra.oneIdeal) := by
    refine ⟨fun R hR => ?_, hVo.1.2⟩
    have hRF : R ∈ F2.X := hX2 ▸ hR.1
    exact (hN.of_princ F2.var h2one.1.1 hRF).2 (isPrincipalAt_oneIdeal R)
  have hVinv2 : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2).F.G.IsCoveredByInvariantCharts V := by
    show F2.G.IsCoveredByInvariantCharts V
    rw [hloc2.G_eq]; exact hVinv
  obtain ⟨FP, cP, hXP, hlocP, ppP⟩ := hLE (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) BirationalAlgebra.oneIdeal V h2one hVo2 ⟨η.R, hξV⟩ hVinv2
  have husP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.SncWhereRadiusUnit (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) FP cP ppP) := hUS.2 _ FP cP ppP hus2 hlocP
  have hπP : ∀ R ∈ V, FP.π R = Desingularization.LogRegularModels.pullback A.space A.F.π R := by
    intro R hR
    have hRF : R ∈ F2.X := hX2 ▸ hR.1
    rw [hlocP.π_eq R (hXP ▸ hR)]
    show Desingularization.LogRegularModels.pullback F2.X F2.π R = _
    rw [pullback_apply_of_mem hI F2.var F2.idl hRF, hloc2.π_eq R hRF]
  have hPone : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) FP cP ppP).IsStable BirationalAlgebra.oneIdeal := by
    have := ((hSO A.K A.j FP cP).2 FP.π FP.π (hSO A.K A.j FP cP).1 (hSO A.K A.j FP cP).1).2.2 0
    rwa [pow_zero_eq_oneIdeal] at this
  have hLK2 := hLK A I2 F2 c2 pp2 hloc2
  have hLKP := hLK (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) BirationalAlgebra.oneIdeal FP cP ppP hlocP
  have hξF2 : η.R ∈ F2.X := by rw [hX2]; exact hξW2
  have hξFP : η.R ∈ FP.X := by rw [hXP]; exact hξV
  have hsstP : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable cP (closureIdeal η.R) :=
    hLKP.2.2.2.2.2.1 η.R hξF2 hξFP (hLK2.2.2.2.2.2.1 η.R hξX hξF2 hsst)
  have hSH : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.StratumHypotheses (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) FP cP ppP) η.R 0 c (fun i => i.elim0) FP.π BirationalAlgebra.oneIdeal := by
    refine ⟨hξFP, hne, hsstP, ⟨(hSO A.K A.j FP cP).1, ppP⟩, ?_, ⟨hPone, fun R _ => isPrincipalAt_oneIdeal R⟩,
      fun R hR => apply_subset_of_isCoherentIdeal hI hV FP.var FP.idl hR, fun i => i.elim0, ?_, Or.inr rfl,
      fun R _ h => (h R.one_mem).elim, husP⟩
    · rw [hπP η.R hξV, hI.pull_self hX hπI hξX]; exact hπξ
    · intro R hR hle h1
      have hRV : R ∈ V := hXP ▸ hR
      rw [hπP R hRV] at h1
      obtain ⟨hRX, h1π⟩ := (hmv2 R).1 ⟨hRV.1, h1⟩
      have h1b : (1 : A.K) ∈ b R := by
        have := hRV.2 (by rw [hI.pull_self hX hPM hRX]; exact one_mem_pow_of_one_mem h1π M)
        rwa [hI.pull_self hX hbI hRX] at this
      obtain ⟨C, bb, hsncC, hr, hcl⟩ := hcut R hRX hle h1π h1b
      have he : FP.π R = A.F.π R := by rw [hπP R hRV, hI.pull_self hX hπI hRX]
      exact cutWithBoundaryIdeals_of_isCutOutByBoundary he ⟨C, bb, hsncC, hr, hcl⟩
  have hcodP := (hLKP.1 m 0 (hLK2.1 m 0 hcod hsm).1 (hLK2.1 m 0 hcod hsm).2)
  obtain ⟨Js, hJs, -, hJsnc, -⟩ := hLS (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) FP cP ppP) η.R 0 c m 0 _ FP.π BirationalAlgebra.oneIdeal hSH (by omega) hcodP.1 hcodP.2
  obtain ⟨hJb, -, hnblV⟩ := hCS (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F2 c2 pp2) FP cP hlocP Js hJs
  obtain ⟨⟨I3, hI3, heq3⟩, -⟩ := hModelAsFrame A I2 F2 c2 hloc2 hX2 _ hJb
  refine ⟨I3, hI3, fun w' hw' => ?_⟩
  have hvar3 := hN.var hX hI3.1.1
  have hmod3 : A.F.IsNormalizedBlowupModel (Desingularization.LogRegularModels.normalizedBlowup A.space I3) := ⟨I3, hI3.1, rfl⟩
  have hξW3 : η.R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I3 := (((hM.var hmod3).2.2.2.2.2 η.R).2 ⟨hξX, hπξ⟩).1
  obtain ⟨F3, c3, hX3, hloc3, pp3⟩ := hLE A I3 (Desingularization.LogRegularModels.normalizedBlowup A.space I3) hI3 (isOpenSubspace_self hV hvar3.1) ⟨η.R, hξW3⟩
    (hvar3.2.2.2 A.F.G A.F.inv hI3.1.2.1)
  have hξF3 : η.R ∈ F3.X := by rw [hX3]; exact hξW3
  have hmod3' : A.F.IsNormalizedBlowupModel F3.X := ⟨I3, hI3.1, hX3⟩
  have hclI : Desingularization.LogRegularModels.IsCoherentIdeal F3.X (closureIdeal η.R) := (hI.closure F3.var hξF3 hne).1
  have hsst3 : _root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.IsStrictlyStable c3 (closureIdeal η.R) := (hLK A I3 F3 c3 pp3 hloc3).2.2.2.2.2.1 η.R hξX hξF3 hsst
  have hNn : (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F3 c3 pp3).IsStable (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) :=
    ((hStrictlyStable (_root_.Desingularization.FunctorialResolution.BlockChains.SingularLocusIdeals.withFrame A F3 c3 pp3)).2.2.2.2.2.2.2.2.2 (closureIdeal η.R) hclI hsst3).2 1
  have hNnI : Desingularization.LogRegularModels.IsCoherentIdeal F3.X (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) := hNn.1.1
  have hNeq := (hModelAsFrame A I3 F3 c3 hloc3 hX3 _ hNn).2
  have hF3X : BirationalAlgebra.LiesOver F3.X A.space := by rw [hX3]; exact hvar3.2.1.1
  have hπ3 : Desingularization.LogRegularModels.IsCoherentIdeal F3.X F3.π := F3.idl
  have hNη : Desingularization.LogRegularModels.idealNorm F3.X (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) η < 1 := by
    obtain ⟨R, ⟨hR, hcR⟩, -⟩ := hM.centre hmod3' hη.1.1
    rw [(hP.norm_ops F3.var hclI ((hI.ops hπ3 hπ3).2.2.1 1) ⟨R, hR, hcR⟩).2.1,
      (hP.norm_ops F3.var hπ3 hπ3 ⟨R, hR, hcR⟩).2.2.1 1, pow_one,
      idealNorm_congr (fun R hR => hloc3.π_eq R hR) η, hP.norm_pull hX F3.var hF3X hπI ⟨R, hR, hcR⟩, hηπ]
    have h0 : Desingularization.LogRegularModels.idealNorm F3.X (closureIdeal η.R) η ≤ 0 := by
      apply idealNorm_le le_rfl
      intro R' hR' hc' f hf
      have := hf.2 hc'.1
      exact le_of_eq ((η.supp f this.1).2 this.2)
    have : Real.exp (-1) < 1 := by simp
    exact max_lt (by linarith) this
  have hmodX : A.F.IsNormalizedBlowupModel A.space := (hM.self A.F).1
  obtain ⟨U1, hU1o, hU1⟩ := (@continuousOn_iff' _ _ A.F.normTopology _ _ _).1 (hTubeTopology.cont hmodX hbM.1.1)
    (Set.Ioi (Real.exp (-(M : ℝ)))) isOpen_Ioi
  obtain ⟨U2, hU2o, hU2⟩ := (@continuousOn_iff' _ _ A.F.normTopology _ _ _).1 (hTubeTopology.cont hmod3' hNnI)
    (Set.Iio 1) isOpen_Iio
  refine ⟨U1 ∩ U2, @IsOpen.inter _ A.F.normTopology _ _ hU1o hU2o, ⟨?_, ?_⟩, ?_⟩
  · have : w' ∈ Desingularization.LogRegularModels.idealNorm A.space (addIdeal b (powIdeal A.F.π M)) ⁻¹' Set.Ioi (Real.exp (-(M : ℝ))) ∩ A.F.link := by
      refine ⟨?_, hw'.1⟩
      show Real.exp (-(M : ℝ)) < A.idealNorm (addIdeal b (powIdeal A.F.π M)) w'
      rw [hw'.2 _ hbM, ← hη.2 _ hbM, ← hpowL η hη.1]
      exact hbMη
    rw [hU1] at this; exact this.1
  · have : w' ∈ Desingularization.LogRegularModels.idealNorm F3.X (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) ⁻¹' Set.Iio 1 ∩ A.F.link := by
      refine ⟨?_, hw'.1⟩
      show Desingularization.LogRegularModels.idealNorm F3.X (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) w' < 1
      rw [hNeq w hw w' hw', ← hNeq w hw η hη]
      exact hNη
    rw [hU2] at this; exact this.1
  rintro u ⟨⟨hu1, hu2⟩, huL⟩
  have hv1 : Real.exp (-(M : ℝ)) < Desingularization.LogRegularModels.idealNorm A.space (addIdeal b (powIdeal A.F.π M)) u := by
    have : u ∈ U1 ∩ A.F.link := ⟨hu1, huL⟩
    rw [← hU1] at this; exact this.1
  have hv2 : Desingularization.LogRegularModels.idealNorm F3.X (addIdeal (closureIdeal η.R) (powIdeal F3.π 1)) u < 1 := by
    have : u ∈ U2 ∩ A.F.link := ⟨hu2, huL⟩
    rw [← hU2] at this; exact this.1
  obtain ⟨R3, ⟨hCentreMemBlowup, hc3⟩, -⟩ := hM.centre hmod3' huL.1
  have hR3A : R3 ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I3 := by rw [← hX3]; exact hCentreMemBlowup
  have hR3' : R3 ∈ Desingularization.LogRegularModels.normalizedBlowup F2.X (Desingularization.LogRegularModels.extendByClosure FP.X (BirationalAlgebra.integralClosureIdeal Js)) := by rw [← heq3]; exact hR3A
  have hR3c := hR3'
  obtain ⟨R2, hR2F, -, -, -, -, -, -, hd32⟩ := hR3c
  have hR2W : R2 ∈ Desingularization.LogRegularModels.normalizedBlowup A.space I2 := hX2 ▸ hR2F
  have hc2 := hasCenter_of_dominates hc3 hd32
  have hR2V : R2 ∈ V := ⟨hR2W, pullback_pow_subset_of_idealNorm_lt hB hI hV hP hX hW2 hW2X hbI hπI (fun R hR => (hprf R hR).2)
    hR2W hc2 (by rw [hpowL u huL]; exact hv1)⟩
  have hR2P : R2 ∈ FP.X := by rw [hXP]; exact hR2V
  have hle : R3 ≤ η.R := by
    by_contra hn
    have h1 : (1 : A.K) ∈ addIdeal (closureIdeal η.R) (powIdeal F3.π 1) R3 :=
      Submodule.subset_span (Or.inl ⟨R3.one_mem, fun h => absurd h hn⟩)
    have := ((hP.norm_ops F3.var hNnI hNnI ⟨R3, hCentreMemBlowup, hc3⟩).2.2.2.2.2.2 R3 hCentreMemBlowup hc3).2 h1
    linarith
  have hR3P : R3 ∈ Desingularization.LogRegularModels.normalizedBlowup FP.X Js := by
    rw [hnblV]; exact ⟨hR3', R2, hR2P, hd32⟩
  have hsnc3 := hJsnc R3 hR3P hle
  have hloc3R : BirationalAlgebra.IsLocalSubalgebra R3 := hP.cen_loc hc3
  have e3 : Desingularization.LogRegularModels.pullback FP.X FP.π R3 = A.uniformizerIdeal R3 := by
    rw [((hLF _ _ FP cP hlocP).2.2.2.1 R3 hloc3R ⟨R2, hR2P, hd32⟩).1]
    exact ((hLF A I2 F2 c2 hloc2).2.2.2.1 R3 hloc3R ⟨R2, hR2F, hd32⟩).1
  have hgood : Desingularization.LogRegularModels.IsLogRegular A.uniformizerIdeal R3 := by
    obtain ⟨C, -⟩ := hsnc3
    exact ⟨(e3 ▸ C : Desingularization.LogRegularModels.LogCoordinates R3 (A.uniformizerIdeal R3))⟩
  obtain ⟨R0, hR0, hd20⟩ := hW2X R2 hR2W
  obtain ⟨a, -, ha⟩ := (hprf R2 hR2W).1
  have hpJ : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space J) R3 := by
    refine ⟨a, ?_⟩
    calc Desingularization.LogRegularModels.pullback A.space J R3 = Desingularization.LogRegularModels.spanIn R3 (J R0) := hI.pull_at hX hR0 hloc3R (dominates_trans hd32 hd20)
      _ = Desingularization.LogRegularModels.spanIn R3 (Desingularization.LogRegularModels.spanIn R2 (J R0)) := (spanIn_spanIn_of_le hd32.1 _).symm
      _ = Desingularization.LogRegularModels.spanIn R3 (Desingularization.LogRegularModels.spanIn R2 {a}) := by
        rw [← hI.pull_at hX hR0 (isLocalSubalgebra_of_mem hB hV hW2 hR2W) hd20, ha]
      _ = Desingularization.LogRegularModels.spanIn R3 {a} := spanIn_spanIn_of_le hd32.1 _
  exact (hPrincipalizationCalculus A u huL I3 I3 J hI3 hI3 hJ).2.2.2.1 R3 ⟨hR3A, hc3⟩ hgood hpJ
end Desingularization.SemistableReduction.SingularLocusIdeals
