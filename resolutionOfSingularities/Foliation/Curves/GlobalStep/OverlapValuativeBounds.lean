import Foliation.Curves.GlobalStep.TwistedBracketPrincipalBound

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_of_valuative_test_on_analyticFrameSet [Desingularization.PerfectBaseField k] {W V : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β)
    (hV : IsNormalVariety V) (hO : LiesOver V W) {R : Subalgebra k K} (hR : R ∈ V) {x : K}
    (hoff : (1 : K) ∈ pullback W β R → x ∈ R)
    (hL : ∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R → w.pt.v x ≤ 1) : x ∈ R := by
  rw [(ChartProperties.valuativeCriterion k).mem (Seeing.isPoint_of_mem_isVariety hV hR)]
  intro w hwt hc
  by_cases h1 : (1 : K) ∈ pullback W β R
  · exact (hc.2 x (hoff h1)).1
  · obtain ⟨w', hw'L, t, ht, hpow, hw'c⟩ := exists_isRpow_mem_analyticFrameSet_centre hW hβ hO hR h1 hwt hc
    have h := hL ⟨w', hw'L⟩ (by show w'.R = ⊤; rw [hpow.1]; exact hwt) hw'c
    change w'.v x ≤ 1 at h
    rw [hpow.2] at h
    by_contra hgt
    push_neg at hgt
    have := Real.one_lt_rpow hgt ht
    linarith

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem le_psi_of_centre_mem_superlevel (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingPairData D X W β) {q : ℚ} (hq : q ∈ psiThresholds)
    {R : Subalgebra k K} (hR : R ∈ G.psiGePart q) (w : AnalyticFrameLocus W β) (hc : w.pt.HasCenter R) : (q : ℝ) ≤ G.ψ w := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hW := GluingDivisorData.isVariety_base hX hF
  have hW₀ := GluingDivisorData.isVariety_normalizedBlowup₀ hX hF G
  have hO := GluingDivisorData.normalizedBlowup₀_over_base hX hF G
  obtain ⟨hRV, q', ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, hq'⟩ := hR
  have hs : SeesPresentation W β G.structureSpace₀ (G.pψ q) := (G.seeψ₀ q hq).1
  have hRW : R ∈ G.normalizedBlowup₀ := (GluingDivisorData.isOpenIn_structureSpace₀ G).1 hRV
  have hfn := idealQuotientPresentation_fn_eq_log_generators hW hW₀ hO hs.1 w hRW hc he1 he2
  obtain ⟨-, -, hp1, hp2, hdiv⟩ := localEquation_generators_isUnitIn_v_div hW hW₀ hO hs.1 w hRW hc he1 he2
  have hle : w.pt.v (e₁ / e₂) ≤ 1 := (hc.2 _ hq').1
  rw [hdiv, div_le_one hp2] at hle
  have hlog : Real.log (w.pt.v e₁) ≤ Real.log (w.pt.v e₂) := Real.log_le_log hp1 hle
  have hψ := congrFun (G.ψ_fn q hq) w
  have hN : (0 : ℝ) < (G.pψ q).N := by exact_mod_cast hs.1.2.2
  rw [hψ] at hfn
  nlinarith

theorem three_mem_psiThresholds : (3 : ℚ) ∈ psiThresholds := by simp [psiThresholds]

theorem overlap_isVariety_and_over (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingBlowupData D X W β) {R' : Subalgebra k K}
    (hR' : R' ∈ G.mergeBlowup) : IsNormalVariety G.pairData.chiNonnegPart₀ ∧ IsNormalVariety G.mergeBlowup ∧ LiesOver G.mergeBlowup G.pairData.chiNonnegPart₀ ∧ LiesOver G.mergeBlowup W ∧
      IsNormalVariety G.pairData.structureSpace₀ ∧ LiesOver G.pairData.chiNonnegPart₀ W := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hJ₀ := G.pairData.isFrameSupportedIdeal_isStructure₀.1
  obtain ⟨hW₀v, hW₀m⟩ := isFrameBlowupModel_isVariety_modif hWv (⟨_, hJ₀, rfl⟩ : IsFrameBlowupModel W β G.pairData.normalizedBlowup₀)
  have hVχo : IsOpenSubspace G.pairData.chiNonnegPart₀ G.pairData.normalizedBlowup₀ := GluingDivisorData.isOpenIn_chiNonnegPart₀ hX hF G.pairData
  obtain ⟨haI, -, hanbl, -⟩ := G.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.mergeBlowup = normalizedBlowup G.pairData.chiNonnegPart₀ G.mergeCentre := hanbl.symm
  have hR'' := hR'
  rw [hV01eq] at hR''
  obtain ⟨R₀, hR₀, -⟩ := over_nbl_self _ _ R' hR''
  have hVχv : IsNormalVariety G.pairData.chiNonnegPart₀ := (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v hVχo ⟨R₀, hR₀⟩
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hV01v : IsNormalVariety G.mergeBlowup := by rw [hV01eq]; exact hnv.1
  have hOv : LiesOver G.mergeBlowup G.pairData.chiNonnegPart₀ := by rw [hV01eq]; exact hnv.2.1.1
  have hVχW : LiesOver G.pairData.chiNonnegPart₀ W := fun R hR => hW₀m.1 R (hVχo.1 hR)
  exact ⟨hVχv, hV01v, hOv, over_trans hOv hVχW,
    (ChartProperties.normalVarietyProperties k).openVar K _ _ hW₀v (GluingDivisorData.isOpenIn_structureSpace₀ G.pairData) ⟨R₀, GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀⟩, hVχW⟩

theorem pow_div_pow_mem_on_overlap (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R₀ R' : Subalgebra k K}
    (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiGePart 3) (hR' : R' ∈ G.blowupData.mergeBlowup) (hd : Dominates R' R₀) :
    ∀ T e : K, G.Iτ R₀ = spanIn R₀ {T} → G.deltaDiffIdeal R' = spanIn R' {e} → T ^ G.deltaDiffMult / e ^ G.tauMult ∈ R' := by
  intro T e hT he
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, -⟩ := overlap_isVariety_and_over hX hF G.blowupData hR'
  have hR₀V : R₀ ∈ G.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  obtain ⟨hN, hIhI, hIhc, -⟩ := G.isDeltaDiffIdeal
  have hT0 : T ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G) hR₀V hT
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hR' he
  have hTR₀ : T ∈ R₀ := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Iτ G) hR₀V).1
    (hT ▸ mem_spanIn_singleton_self R₀ T)
  have hat := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV01v) hIhI hR'
  have heR : e ∈ R' := hat.1 (he ▸ mem_spanIn_singleton_self R' e)
  apply mem_of_valuative_test_on_analyticFrameSet hWv hβ hV01v hV01W hR'
  · intro h1
    obtain ⟨-, n, hn⟩ := hIhc R' hR' h1
    rw [one_pow, hat.2.1, he] at hn
    have hu : IsUnitIn R' e := isUnitIn_of_one_mem_spanIn heR hn
    rw [div_eq_mul_inv, ← inv_pow]
    exact R'.mul_mem (R'.pow_mem (hd.1 hTR₀) _) (R'.pow_mem hu.2.2 _)
  · intro wl hwt hc
    have hwχ : 0 ≤ G.blowupData.pairData.χ wl := by
      have : wl ∈ tube W β G.blowupData.mergeBlowup := ⟨R', hR', hc⟩
      have h := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart.2.2.2
      change tube W β G.blowupData.mergeBlowup = _ at h
      rw [h] at this; exact this
    have hc₀ : wl.pt.HasCenter R₀ := centre_of_dominates hc hd
    have hψ3 : (3 : ℝ) ≤ G.blowupData.pairData.ψ wl := by
      have := le_psi_of_centre_mem_superlevel hX hF G.blowupData.pairData three_mem_psiThresholds hR₀.2 wl hc₀
      exact_mod_cast this
    have hwτ := G.isTauAndBIdeals.2.2.2.2.2.2.1 wl ⟨R₀, hR₀V, hc₀⟩
    have hnT : idealNorm G.blowupData.pairData.structureSpace₀ G.Iτ wl.pt = wl.pt.v T := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := G.Iτ) hV₀v hR₀V hc₀ (Set.finite_singleton T)
        (Set.singleton_nonempty T) (Set.singleton_subset_iff.2 hTR₀) hT
      rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
    have hne : idealNorm G.blowupData.mergeBlowup G.deltaDiffIdeal wl.pt = wl.pt.v e := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := G.deltaDiffIdeal) hV01v hR' hc (Set.finite_singleton e)
        (Set.singleton_nonempty e) (Set.singleton_subset_iff.2 heR) he
      rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
    have hwh := G.deltaDiffVal_le.2 wl hwχ
    change negLogIdealNorm G.blowupData.mergeBlowup G.deltaDiffIdeal wl.pt / G.deltaDiffMult ≤ G.deltaDiffBound at hwh
    unfold negLogIdealNorm at hwτ hwh
    rw [hnT] at hwτ
    rw [hne] at hwh
    have hvT := pt_v_pos wl.pt hwt hT0
    have hve := pt_v_pos wl.pt hwt he0
    rw [pt_v_div wl.pt hwt _ (pow_ne_zero _ he0), pt_v_pow wl.pt hwt, pt_v_pow wl.pt hwt,
      div_le_one (pow_pos hve _), ← Real.log_le_log_iff (pow_pos hvT _) (pow_pos hve _), Real.log_pow,
      Real.log_pow]
    have hC : (0 : ℝ) < G.deltaDiffBound := by exact_mod_cast G.deltaDiffVal_le.1
    have hNr : (0 : ℝ) < G.deltaDiffMult := by exact_mod_cast hN
    have hmr : (0 : ℝ) < G.tauMult := by exact_mod_cast GluingDivisorData.m_pos G
    have hmax : (1 : ℝ) ≤ max 0 (G.blowupData.pairData.ψ wl - 2) := le_max_of_le_right (by linarith)
    have h1 : -Real.log (wl.pt.v e) ≤ G.deltaDiffMult * G.deltaDiffBound := by
      rw [div_le_iff₀ hNr] at hwh; linarith
    have h2 : (G.tauMult : ℝ) * G.deltaDiffBound ≤ -Real.log (wl.pt.v T) := by
      rw [hwτ]
      have h3 : G.deltaDiffBound * 1 ≤ G.deltaDiffBound * max 0 (G.blowupData.pairData.ψ wl - 2) := mul_le_mul_of_nonneg_left hmax hC.le
      have h4 := mul_le_mul_of_nonneg_left h3 hmr.le
      linarith
    nlinarith

theorem div_pow_mem_of_negLogIdealNorm_ge (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {c : IdealSheaf k K}
    (hc : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ c) (hcc : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ c (pullback W β)) {K₁ : ℝ}
    (hcb : ∀ w : AnalyticFrameLocus W β, 0 ≤ G.blowupData.pairData.χ w → negLogIdealNorm G.blowupData.pairData.chiNonnegPart₀ c w.pt ≤ K₁)
    {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀) (hR' : R' ∈ G.blowupData.mergeBlowup) (hd : Dominates R' R₀)
    {φ : K} (hφ : pullback G.blowupData.pairData.chiNonnegPart₀ c R' = spanIn R' {φ}) {x : K} (hx0 : x ≠ 0) (hxR : x ∈ R₀)
    (hxL : ∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R₀ → (G.tauMult : ℝ) * K₁ ≤ - Real.log (w.pt.v x)) :
    x / φ ^ G.tauMult ∈ R' := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hVχv, hV01v, hOv, hV01W, -, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hR'
  have hP := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv hc
  have hφ0 : φ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hP.1 hR' hφ
  have hat := (ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV01v) hP.1 hR'
  have hφR : φ ∈ R' := hat.1 (hφ ▸ mem_spanIn_singleton_self R' φ)
  apply mem_of_valuative_test_on_analyticFrameSet hWv hβ hV01v hV01W hR'
  · intro h1
    have hpp : pullback G.blowupData.pairData.chiNonnegPart₀ (pullback W β) R' = pullback W β R' :=
      (ChartProperties.idealSheafAxioms k).pull_pull hWv hVχv hVχW (Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR') (hOv R' hR')
    have hcos := hP.2.1 (pullback W β) hcc R' hR'
    rw [hpp] at hcos
    obtain ⟨-, n, hn⟩ := hcos h1
    rw [one_pow, hat.2.1, hφ] at hn
    have hu : IsUnitIn R' φ := isUnitIn_of_one_mem_spanIn hφR hn
    rw [div_eq_mul_inv, ← inv_pow]
    exact R'.mul_mem (hd.1 hxR) (R'.pow_mem hu.2.2 _)
  · intro wl hwt hcw
    have hwχ : 0 ≤ G.blowupData.pairData.χ wl := by
      have : wl ∈ tube W β G.blowupData.mergeBlowup := ⟨R', hR', hcw⟩
      have h := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart.2.2.2
      change tube W β G.blowupData.mergeBlowup = _ at h
      rw [h] at this; exact this
    have hc₀ : wl.pt.HasCenter R₀ := centre_of_dominates hcw hd
    have h1 := hcb wl hwχ
    have hnp : idealNorm G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ c) wl.pt = idealNorm G.blowupData.pairData.chiNonnegPart₀ c wl.pt :=
      (ChartProperties.valuationPointAxioms k).norm_pull hVχv hV01v hOv hc ⟨R', hR', hcw⟩
    have hnφ : idealNorm G.blowupData.mergeBlowup (pullback G.blowupData.pairData.chiNonnegPart₀ c) wl.pt = wl.pt.v φ := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := pullback G.blowupData.pairData.chiNonnegPart₀ c) hV01v hR' hcw (Set.finite_singleton φ)
        (Set.singleton_nonempty φ) (Set.singleton_subset_iff.2 hφR) hφ
      rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
    unfold negLogIdealNorm at h1
    rw [← hnp, hnφ] at h1
    have h2 := hxL wl hwt hc₀
    have hvx := pt_v_pos wl.pt hwt hx0
    have hvφ := pt_v_pos wl.pt hwt hφ0
    rw [pt_v_div wl.pt hwt _ (pow_ne_zero _ hφ0), pt_v_pow wl.pt hwt, div_le_one (pow_pos hvφ _),
      ← Real.log_le_log_iff hvx (pow_pos hvφ _), Real.log_pow]
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    have h3 : (G.tauMult : ℝ) * (-Real.log (wl.pt.v φ)) ≤ G.tauMult * K₁ := mul_le_mul_of_nonneg_left h1 hmr
    linarith

end

end Foliation.Curves.GlobalStep
