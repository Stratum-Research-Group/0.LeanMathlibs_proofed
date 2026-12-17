import Foliation.Curves.GlobalStep.ChartsAndPositiveParts

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

theorem deltaDifferenceBoundedPushforwardIdeal : DeltaDifferenceBoundedPushforwardIdeal.{u} := by
  intro k K _ _ _ _ D X W β hX hF G N Ih hD3
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hB01, hO01, -, -⟩ := G.mergeBlowupPreGoodInModel
  obtain ⟨hW01v, hW01m⟩ := isFrameBlowupModel_isVariety_modif hWv hB01
  obtain ⟨haI, hacos, hanbl, htube⟩ := G.mergeBlowupIsNormalizedBlowupOfChiPart
  obtain ⟨hN, hIh, hIhc, -⟩ := hD3
  have hO : LiesOver G.mergeModel W := hW01m.1

  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  have hW₀B : IsFrameBlowupModel W β G.pairData.normalizedBlowup₀ := ⟨G.pairData.modelIdeal₀, hJ₀, rfl⟩
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv hW₀B
  have hV₀o : IsOpenSubspace G.pairData.structureSpace₀ G.pairData.normalizedBlowup₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.2.2.1.1
  have hVχo : IsOpenSubspace G.pairData.chiNonnegPart₀ G.pairData.normalizedBlowup₀ :=
    GluingBlowupData.isOpenIn_posPart hWv hW₀v hW₀m.1 hV₀o G.pairData.seeχ₀.1
  have hVχW : LiesOver G.pairData.chiNonnegPart₀ W := fun R hR => hW₀m.1 R (hVχo.1 hR)
  have htχ : tube W β G.pairData.chiNonnegPart₀ = {w | 0 ≤ G.pairData.χ w} := (tubeOfChiPartEqNonnegLocus k K D X W β hX hF G.pairData).1
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨B, hB⟩ := GluingBlowupData.exists_bound_negLogIdealNorm_on_tube hX hF hB01 hO01 hIh hIhc
    refine ⟨(B : ℚ) + 1, by positivity, fun w hw => ?_⟩
    have hwt : w ∈ tube W β (G.pairData.mergeBlowup G.cartierMult G.betaExp) := by rw [htube]; exact hw
    have h1 := hB w hwt
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    show negLogIdealNorm (G.pairData.mergeBlowup G.cartierMult G.betaExp) Ih w.pt / N ≤ (((B : ℚ) + 1 : ℚ) : ℝ)
    push_cast
    rcases le_or_gt 0 (negLogIdealNorm (G.pairData.mergeBlowup G.cartierMult G.betaExp) Ih w.pt) with h0 | h0
    · have := div_le_self h0 hN1
      linarith
    · have : negLogIdealNorm (G.pairData.mergeBlowup G.cartierMult G.betaExp) Ih w.pt / N < 0 := div_neg_of_neg_of_pos h0 (by linarith)
      linarith
  ·
    intro C hC R hR e bR he hIhR hbR
    have hRW01 : R ∈ G.mergeModel := hO01.1 hR
    obtain ⟨R₀, hR₀, hd⟩ := hO R hRW01
    have hRpt : IsPoint R := Seeing.isPoint_of_mem_isVariety hW01v hRW01
    have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_isPoint hRpt
    have hb0 : bR ≠ 0 := pull_generator_ne_zero hWv hβ hR₀ hd hbR
    have hbm : bR ∈ R := pull_generator_mem hWv hβ hR₀ hRl hd hbR
    have hat := (ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self_of_isOpenIn hO01) hIh hR
    have hem : e ∈ R := hat.1 (hIhR ▸ mem_spanIn_singleton_self R e)
    rw [(ChartProperties.valuativeCriterion k).mem hRpt]
    intro w hwt hwc
    rw [pt_v_div w hwt _ (pow_ne_zero _ he), pt_v_pow w hwt, pt_v_pow w hwt]
    have hve := pt_v_pos w hwt he
    have hvb := pt_v_pos w hwt hb0
    have hvb1 : w.v bR ≤ 1 := (hwc.2 bR hbm).1
    rw [div_le_one (pow_pos hve _)]
    by_cases h1 : (1 : K) ∈ pullback W β R
    ·
      obtain ⟨-, n, hn⟩ := hIhc R hR h1
      rw [one_pow, hat.2.1, hIhR] at hn
      have hu : IsUnitIn R e := isUnitIn_of_one_mem_spanIn hem hn
      have hvi : w.v e⁻¹ ≤ 1 := (hwc.2 e⁻¹ hu.2.2).1
      rw [pt_v_inv w hwt he] at hvi
      have hve1 : w.v e ≤ 1 := (hwc.2 e hem).1
      have : w.v e = 1 := le_antisymm hve1 (by
        by_contra hlt; rw [not_le] at hlt
        have := one_lt_inv_iff₀.2 ⟨hve, hlt⟩
        linarith)
      rw [this, one_pow]
      exact pow_le_one₀ hvb.le hvb1
    ·
      obtain ⟨w', hw'L, t, ht, hpow, hw'c⟩ := exists_isRpow_mem_analyticFrameSet_centre hWv hβ hO hRW01 h1 hwt hwc
      let wl : AnalyticFrameLocus W β := ⟨w', hw'L⟩
      have hwtube : wl ∈ tube W β (G.pairData.mergeBlowup G.cartierMult G.betaExp) := ⟨R, hR, hw'c⟩
      rw [htube] at hwtube
      have hwh := hC.2 wl hwtube
      have hnI : idealNorm (G.pairData.mergeBlowup G.cartierMult G.betaExp) Ih w' = w'.v e := by
        rw [(ChartProperties.valuationPointAxioms k).norm_res hW01v hO01.1 ⟨R, hR, hw'c⟩]
        obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := Ih) hW01v hRW01 hw'c (Set.finite_singleton e)
          (Set.singleton_nonempty e) (Set.singleton_subset_iff.2 hem) hIhR
        rw [Set.mem_singleton_iff.1 hg] at hgv
        exact hgv
      have hnb : idealNorm W β w' = w'.v bR := inorm_eq_v_generator hWv hW01v hO hβ hRW01 hw'c hbR
      have hL : idealNorm W β w' = Real.exp (-1) := hw'L.2
      rw [hnb, hpow.2] at hL
      have hwh' : negLogIdealNorm (G.pairData.mergeBlowup G.cartierMult G.betaExp) Ih w' / N ≤ C := hwh
      unfold negLogIdealNorm at hwh'
      rw [hnI, hpow.2, Real.log_rpow hve] at hwh'
      have hLl := congrArg Real.log hL
      rw [Real.log_rpow hvb, Real.log_exp] at hLl

      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hta : t * (-Real.log (w.v e)) ≤ N * C := by
        have := (div_le_iff₀ hNpos).1 hwh'
        nlinarith
      have hCnum : (0 : ℤ) < C.num := Rat.num_pos.2 hC.1
      have hc : ((C.num.toNat : ℕ) : ℝ) = (C : ℝ) * C.den := by
        have h1 : ((C.num.toNat : ℕ) : ℤ) = C.num := Int.toNat_of_nonneg hCnum.le
        have h2 : (C : ℝ) * (C.den : ℝ) = (C.num : ℝ) := by
          have := Rat.mul_den_eq_num C
          exact_mod_cast this
        rw [h2]
        exact_mod_cast h1
      rw [← Real.log_le_log_iff (pow_pos hvb _) (pow_pos hve _), Real.log_pow, Real.log_pow]
      push_cast
      rw [hc]
      have hd0 : (0 : ℝ) < C.den := by exact_mod_cast C.den_pos

      have hlb : Real.log (w.v bR) = -1 / t := by field_simp; linarith
      rw [hlb]
      have : t * (-Real.log (w.v e)) ≤ N * C := hta
      have key : -Real.log (w.v e) ≤ N * C / t := by rw [le_div_iff₀ ht]; linarith
      have : (C.den : ℝ) * (-Real.log (w.v e)) ≤ C.den * (N * C / t) := mul_le_mul_of_nonneg_left key hd0.le
      have e1 : (N : ℝ) * ((C : ℝ) * C.den) * (-1 / t) = - (C.den * (N * C / t)) := by ring
      rw [e1]
      linarith
  ·
    by_cases hne : G.pairData.chiNonnegPart₀.Nonempty
    · have hVχv : IsNormalVariety G.pairData.chiNonnegPart₀ := GluingBlowupData.isVariety_of_isOpenIn hW₀v hVχo hne
      have hIh' : IsCoherentIdeal (normalizedBlowup G.pairData.chiNonnegPart₀ G.mergeCentre) Ih := by rw [hanbl]; exact hIh
      obtain ⟨d₀, hd₀⟩ := (ChartProperties.normalizedBlowupComp k) hVχv haI hIh'
      have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
      have hV01v : IsNormalVariety (G.pairData.mergeBlowup G.cartierMult G.betaExp) := by rw [← hanbl]; exact hnv.1
      have hOv : LiesOver (G.pairData.mergeBlowup G.cartierMult G.betaExp) G.pairData.chiNonnegPart₀ := by rw [← hanbl]; exact hnv.2.1.1
      have hMod : IsProperBirational (G.pairData.mergeBlowup G.cartierMult G.betaExp) G.pairData.chiNonnegPart₀ := by rw [← hanbl]; exact hnv.2.1
      have hPa := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haI
      refine ⟨max d₀ 1, fun M hM => ?_⟩
      have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
      have hMd : d₀ ≤ M := le_trans (le_max_left _ _) hM
      have hPM : IsCoherentIdeal (G.pairData.mergeBlowup G.cartierMult G.betaExp) (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M) := ((ChartProperties.idealSheafAxioms k).ops hPa.1 hPa.1).2.2.1 M
      have hJM : IsCoherentIdeal (G.pairData.mergeBlowup G.cartierMult G.betaExp) (mulIdeal Ih (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M)) :=
        ((ChartProperties.idealSheafAxioms k).ops hIh hPM).1
      have hcg := (ChartProperties.closureExtensionProperties k) hVχv hV01v hJM
      have hpull := (hd₀ M hMd).1
      rw [hanbl, ← GluingBlowupData.mulIdeal_comm] at hpull
      refine ⟨hM1, hcg.1, hpull, ?_, ?_⟩
      ·
        intro R hR x hx
        have hxR : x ∈ R := hx.1
        rw [(ChartProperties.normalizedBlowupProperties k).icl_test hVχv hMod (fun R' hR' => Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR') hR]
        intro R' hR' hdR'
        have hR'l : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
        have hx' : x ∈ mulIdeal Ih (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M) R' := hx.2 R' hR' hdR'.1
        have hsub : mulIdeal Ih (powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M) R' ⊆ powIdeal (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) M R' := by
          have hIhs : Ih R' ⊆ R' := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV01v) hIh hR').1
          unfold mulIdeal spanIn
          intro y hy
          rw [SetLike.mem_coe] at hy
          refine Submodule.span_le.2 ?_ hy
          rintro z ⟨a₁, ha₁, b₁, hb₁, rfl⟩
          show a₁ * b₁ ∈ ((Submodule.span R' (pullback G.pairData.chiNonnegPart₀ G.mergeCentre R') ^ M : Submodule R' K) : Set K)
          have := Submodule.smul_mem (Submodule.span R' (pullback G.pairData.chiNonnegPart₀ G.mergeCentre R') ^ M) (⟨a₁, hIhs ha₁⟩ : R') hb₁
          rw [Subalgebra.smul_def, smul_eq_mul] at this
          exact this
        have hx'' := hsub hx'
        rw [GluingBlowupData.powIdeal_pull_eq_spanIn hVχv G.mergeCentre hR hR'l hdR' M] at hx''
        exact ((ChartProperties.integralClosureAxioms k).span (R := R') (I := powIdeal G.mergeCentre M R)).2.2.1 hx''
      ·
        have hπ : IsCoherentIdeal G.pairData.chiNonnegPart₀ (pullback W β) := ((ChartProperties.idealSheafAxioms k).pull_idl hWv (isOpenIn_self hVχv) hVχW hβ).1
        apply hcg.2.2.1 (pullback W β) hπ
        have hpp : ∀ S ∈ G.pairData.mergeBlowup G.cartierMult G.betaExp, pullback G.pairData.chiNonnegPart₀ (pullback W β) S = pullback W β S := fun S hS =>
          (ChartProperties.idealSheafAxioms k).pull_pull hWv hVχv hVχW (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hS) (hOv S hS)
        have hca : IsCosupportedIn (G.pairData.mergeBlowup G.cartierMult G.betaExp) (pullback G.pairData.chiNonnegPart₀ G.mergeCentre) (pullback W β) := by
          intro S hS
          rw [← hpp S hS]
          exact hPa.2.1 _ hacos S hS
        have hcP := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hV01v) hPa.1 hPa.1 hca).2.2.2.1 M
        have hcJ := ((ChartProperties.idealSheafAxioms k).ops_cos (isOpenIn_self hV01v) hIh hPM hIhc).1 hcP
        intro S hS
        rw [hpp S hS]
        exact hcJ S hS
    · have he : G.pairData.chiNonnegPart₀ = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
      have hV01e : G.pairData.mergeBlowup G.cartierMult G.betaExp = ∅ := by
        rw [← hanbl, he]
        ext R'
        simp only [normalizedBlowup, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, -⟩
        exact hR
      refine ⟨1, fun M hM => ⟨hM, GluingBlowupData.isCoherentIdeal_of_eq_empty he _, ?_, ?_, ?_⟩⟩
      · intro R hR; change R ∈ G.pairData.mergeBlowup G.cartierMult G.betaExp at hR; rw [hV01e] at hR; exact hR.elim
      · intro R hR; rw [he] at hR; exact hR.elim
      · intro R hR; rw [he] at hR; exact hR.elim
  ·
    intro M hM
    obtain ⟨hM0, haPI, -, -, haPc⟩ := hM
    obtain ⟨B₁, hB₁⟩ := GluingBlowupData.exists_bound_negLogIdealNorm_on_tube hX hF hW₀B hVχo haI hacos
    obtain ⟨B₂, hB₂⟩ := GluingBlowupData.exists_bound_negLogIdealNorm_on_tube hX hF hW₀B hVχo haPI haPc
    refine ⟨(B₁ : ℚ) + B₂ + 1, by positivity, fun w hw => ?_⟩
    have hwt : w ∈ tube W β G.pairData.chiNonnegPart₀ := by rw [htχ]; exact hw
    have h1 := hB₁ w hwt
    have h2 := hB₂ w hwt
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM0
    have hb1 : (0 : ℝ) ≤ B₁ := Nat.cast_nonneg _
    have hb2 : (0 : ℝ) ≤ B₂ := Nat.cast_nonneg _
    push_cast
    refine ⟨by linarith, ?_⟩
    have : ((B₁ : ℝ) + B₂ + 1) ≤ M * ((B₁ : ℝ) + B₂ + 1) := by nlinarith
    linarith

end Foliation.Curves.GlobalStep
