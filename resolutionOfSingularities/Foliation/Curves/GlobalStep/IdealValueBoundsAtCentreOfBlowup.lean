import Foliation.Curves.GlobalStep.OverlapPrincipalGenerators
import Foliation.Curves.GlobalStep.BoundaryValuationTubes
import Foliation.Curves.GlobalStep.TDerivationStrictBoundAlgebra

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section step2
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem neg_log_absValue_eq_mul_valuation {Q : AddValuation K (WithTop ℤ)} (hk : ∀ c : k, c ≠ 0 → Q (algebraMap k K c) = 0) {w' : SeminormPoint k K}
    {t : ℝ} (hp : IsRpow (FrameOfVariety.pointOfValuation Q hk) w' t) {x : K} (hx : x ≠ 0) {q : ℤ} (hq : Q x = q) :
    -Real.log (w'.v x) = t * q := by
  rw [hp.2, FrameOfVariety.pointOfValuation_v Q hk hx, FrameOfVariety.untopD_eq hq, ← Real.exp_mul, Real.log_exp]; ring

theorem valuation_bounds_at_centre_of_firstBlowup (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R₁ c' : Subalgebra k K}
    (hR₁ : R₁ ∈ G.blowupData.pairData.chiNonnegPart₀) (hc' : c' ∈ G.blowupData.mergeBlowup) (hd : Dominates c' R₁) (Q : AddValuation K (WithTop ℤ))
    (hk : ∀ c : k, c ≠ 0 → Q (algebraMap k K c) = 0) (hQ : ValuationDominates Q (c' : Set K)) {T0 T1 φ e : K}
    (hT0 : G.Iτ R₁ = spanIn R₁ {T0}) (hT1 : G.bIdeal R₁ = spanIn R₁ {T1})
    (hφ : pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre c' = spanIn c' {φ}) (he : G.deltaDiffIdeal c' = spanIn c' {e}) (hpos : 0 < Q T0) :
    G.tauMult • Q φ ≤ Q T1 ∧ G.tauMult • Q (e * φ ^ G.twistExp) ≤ G.twistExp • Q T1 := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  have hWv : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1
  have hβ : IsCoherentIdeal W β := hF.2.1
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hc'
  have hR₁V : R₁ ∈ G.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₁
  have hc'l : IsLocalSubalgebra c' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hc'
  have hR₁l : IsLocalSubalgebra R₁ := Seeing.isLocalSubalgebra_of_mem_isVariety hVχv hR₁
  have hQc' : ∀ x ∈ c', 0 ≤ Q x := fun x hx => (hQ x hx).1
  have hQR₁ : ∀ x ∈ R₁, 0 ≤ Q x := fun x hx => hQc' x (hd.1 hx)
  obtain ⟨haI, -, -, htube⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  obtain ⟨hM0, haPI, haPpull, -, -⟩ := G.twistedPowIdeal_spec

  have hT0R : T0 ∈ R₁ := isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G) hR₁V (hT0 ▸ mem_spanIn_singleton_self R₁ T0)
  have hT1R : T1 ∈ R₁ := isCoherentIdeal_subset hV₀v (GluingDivisorData.isCoherentIdeal_Ib G) hR₁V (hT1 ▸ mem_spanIn_singleton_self R₁ T1)
  have hT00 : T0 ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G) hR₁V hT0
  have hT10 : T1 ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Ib G) hR₁V hT1
  have hP := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haI
  have hφR : φ ∈ c' := isCoherentIdeal_subset hV01v hP.1 hc' (hφ ▸ mem_spanIn_singleton_self c' φ)
  have hφ0 : φ ≠ 0 := coherentIdeal_generator_ne_zero hV01v hP.1 hc' hφ
  obtain ⟨hN, hIhI, -, -⟩ := G.isDeltaDiffIdeal
  have heR : e ∈ c' := isCoherentIdeal_subset hV01v hIhI hc' (he ▸ mem_spanIn_singleton_self c' e)
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v hIhI hc' he
  have hpa' : pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) c' = spanIn c' {e * φ ^ G.twistExp} := by
    rw [haPpull c' hc']
    exact mulIdeal_eq_spanIn_mul_of_principal he (IdealExtension.powIdeal_eq_spanIn_pow hφ G.twistExp)
  have hP' := (ChartProperties.idealSheafAxioms k).pull_idl hVχv (isOpenIn_self hV01v) hOv haPI
  have hφ'R : e * φ ^ G.twistExp ∈ c' := c'.mul_mem heR (c'.pow_mem hφR _)
  have hφ'0 : e * φ ^ G.twistExp ≠ 0 := mul_ne_zero he0 (pow_ne_zero _ hφ0)

  have hB1 : (1 : K) ∉ pullback W β R₁ := by
    intro h1
    obtain ⟨-, n, hn⟩ := GluingDivisorData.isCosupportedIn_Iτ G R₁ hR₁V h1
    rw [one_pow, spanIn_isCoherentIdeal_eq hV₀v (GluingDivisorData.isCoherentIdeal_Iτ G) hR₁V, hT0, GluingBlowupData.mem_spanIn_singleton] at hn
    obtain ⟨r, hr, hrT⟩ := hn
    have := congrArg Q hrT
    rw [AddValuation.map_one, AddValuation.map_mul] at this
    have h0 := hQR₁ r hr
    have : Q T0 ≤ 0 := by
      calc Q T0 ≤ Q r + Q T0 := le_add_of_nonneg_left h0
        _ = 0 := this.symm
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
  obtain ⟨RW, hRW, hdW⟩ := hVχW R₁ hR₁
  have hpullc : pullback W β c' = spanIn c' (pullback W β R₁) := pull_eq_spanIn_of_dominates hWv β hRW hR₁l hc'l hdW hd
  have hBc' : (1 : K) ∉ pullback W β c' := by
    have hgen : ∀ x ∈ β RW, 0 < Q x := by
      intro x hx
      have hxRW : x ∈ RW := isCoherentIdeal_subset hWv hβ hRW hx
      have hxR₁ : x ∈ R₁ := hdW.1 hxRW
      have hxc : x ∈ c' := hd.1 hxR₁
      refine lt_of_le_of_ne (hQc' x hxc) (fun h0 => ?_)
      have hnn : ¬ IsNonunitIn (c' : Set K) x := fun h => by
        have := ((hQ x hxc).2).2 h; rw [← h0] at this; exact lt_irrefl _ this
      rw [isNonunitIn_iff_mem_nonUnits hxc] at hnn
      have hu : ¬ x ∈ nonUnits R₁ := fun h => hnn (hd.2 h)
      have hU : IsUnitIn R₁ x := by
        by_contra hc; exact hu ⟨hxR₁, hc⟩
      apply hB1
      rw [pull_eq_spanIn hWv β hRW hR₁l hdW]
      have : (1 : K) = (⟨x⁻¹, hU.2.2⟩ : R₁) • x := by
        show (1 : K) = x⁻¹ * x; rw [inv_mul_cancel₀ hU.2.1]
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
    have hspan : ∀ (R : Subalgebra k K), (∀ x ∈ R, 0 ≤ Q x) → ∀ S : Set K, (∀ x ∈ S, 0 < Q x) →
        ∀ y ∈ spanIn R S, 0 < Q y := by
      intro R hR S hS y hy
      unfold spanIn at hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hS x hx
      | zero => simp
      | add x y _ _ hx hy => exact lt_of_lt_of_le (lt_min hx hy) (AddValuation.map_add Q _ _)
      | smul a x _ hx =>
        show 0 < Q ((a : K) * x)
        rw [AddValuation.map_mul]; exact lt_of_lt_of_le hx (le_add_of_nonneg_left (hR a a.2))
    have h1 : ∀ y ∈ pullback W β R₁, 0 < Q y := by
      rw [pull_eq_spanIn hWv β hRW hR₁l hdW]
      exact hspan R₁ hQR₁ _ hgen
    intro hone
    rw [hpullc] at hone
    have := hspan c' hQc' _ h1 1 hone
    rw [AddValuation.map_one] at this
    exact lt_irrefl _ this

  set w0 := FrameOfVariety.pointOfValuation Q hk with hw0
  have hw0c : w0.HasCenter c' := FrameOfVariety.pointOfValuation_centre hk hQ
  obtain ⟨w', hw'L, t, ht, hpow, hw'c⟩ := exists_isRpow_mem_analyticFrameSet_centre hWv hβ hV01W hc' hBc' (w := w0) rfl hw0c
  set wl : AnalyticFrameLocus W β := ⟨w', hw'L⟩ with hwl
  have hwt : wl.pt.R = ⊤ := hpow.1
  have hwc : wl.pt.HasCenter c' := hw'c
  have hwc₁ : wl.pt.HasCenter R₁ := centre_of_dominates hwc hd
  have hwχ : 0 ≤ G.blowupData.pairData.χ wl := by
    have : wl ∈ tube W β G.blowupData.mergeBlowup := ⟨c', hc', hwc⟩
    change tube W β G.blowupData.mergeBlowup = _ at htube
    rw [htube] at this; exact this

  obtain ⟨q0, hq0⟩ := exists_int_val_eq_of_ne_zero Q hT00
  obtain ⟨q1, hq1⟩ := exists_int_val_eq_of_ne_zero Q hT10
  obtain ⟨qφ, hqφ⟩ := exists_int_val_eq_of_ne_zero Q hφ0
  obtain ⟨qφ', hqφ'⟩ := exists_int_val_eq_of_ne_zero Q hφ'0
  have hl0 : -Real.log (wl.pt.v T0) = t * q0 := neg_log_absValue_eq_mul_valuation hk hpow hT00 hq0
  have hl1 : -Real.log (wl.pt.v T1) = t * q1 := neg_log_absValue_eq_mul_valuation hk hpow hT10 hq1
  have hlφ : -Real.log (wl.pt.v φ) = t * qφ := neg_log_absValue_eq_mul_valuation hk hpow hφ0 hqφ
  have hlφ' : -Real.log (wl.pt.v (e * φ ^ G.twistExp)) = t * qφ' := neg_log_absValue_eq_mul_valuation hk hpow hφ'0 hqφ'
  have hnorm1 : ∀ (V : Model k K) (J : IdealSheaf k K) (R : Subalgebra k K) (g : K), IsNormalVariety V → R ∈ V →
      wl.pt.HasCenter R → g ∈ R → J R = spanIn R {g} → idealNorm V J wl.pt = wl.pt.v g := by
    intro V J R g hV hR hc hgR hJ
    obtain ⟨⟨g', hg', hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := J) hV hR hc (Set.finite_singleton g)
      (Set.singleton_nonempty g) (Set.singleton_subset_iff.2 hgR) hJ
    rw [Set.mem_singleton_iff.1 hg'] at hgv; exact hgv
  have hwτ := G.isTauAndBIdeals.2.2.2.2.2.2.1 wl ⟨R₁, hR₁V, hwc₁⟩
  have hwb := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.2.2 wl ⟨R₁, hR₁V, hwc₁⟩
  unfold negLogIdealNorm at hwτ hwb
  rw [hnorm1 _ _ R₁ T0 hV₀v hR₁V hwc₁ hT0R hT0, hl0] at hwτ
  rw [hnorm1 _ _ R₁ T1 hV₀v hR₁V hwc₁ hT1R hT1, hl1] at hwb
  have hwa := (G.centreVal_le.2 wl hwχ)
  have hna : idealNorm G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre wl.pt = wl.pt.v φ := by
    rw [← (ChartProperties.valuationPointAxioms k).norm_pull hVχv hV01v hOv haI ⟨c', hc', hwc⟩]
    exact hnorm1 _ _ c' φ hV01v hc' hwc hφR hφ
  have hna' : idealNorm G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) wl.pt = wl.pt.v (e * φ ^ G.twistExp) := by
    rw [← (ChartProperties.valuationPointAxioms k).norm_pull hVχv hV01v hOv haPI ⟨c', hc', hwc⟩]
    exact hnorm1 _ _ c' _ hV01v hc' hwc hφ'R hpa'
  unfold negLogIdealNorm at hwa
  rw [hna, hlφ, hna', hlφ'] at hwa
  obtain ⟨hwa1, hwa2⟩ := hwa

  have hpos' : (0 : ℤ) < q0 := by rw [hq0] at hpos; exact_mod_cast hpos
  have hC : (0 : ℝ) < G.deltaDiffBound := by exact_mod_cast G.deltaDiffVal_le.1
  have hC₁ : (0 : ℝ) < G.centreValBound := by exact_mod_cast G.centreVal_le.1
  have hmr : (0 : ℝ) < G.tauMult := by exact_mod_cast GluingDivisorData.m_pos G
  have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hpos'
  have hψ : 0 < max 0 (G.blowupData.pairData.ψ wl - 2) := by
    by_contra hc; push Not at hc
    have : (G.tauMult : ℝ) * (G.deltaDiffBound * max 0 (G.blowupData.pairData.ψ wl - 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hmr.le (mul_nonpos_of_nonneg_of_nonpos hC.le hc)
    nlinarith
  have hψ2 : 2 < G.blowupData.pairData.ψ wl := by
    rcases le_or_gt (G.blowupData.pairData.ψ wl - 2) 0 with h | h
    · rw [max_eq_left h] at hψ; exact absurd hψ (lt_irrefl _)
    · linarith
  have hmax1 : (1 : ℝ) ≤ max 0 (G.blowupData.pairData.ψ wl - 1) := le_max_of_le_right (by linarith)
  have hb : (G.tauMult : ℝ) * G.centreValBound ≤ t * q1 := by
    rw [hwb]
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmax1 hC₁.le) hmr.le
    linarith

  have hMr : (0 : ℝ) ≤ G.twistExp := Nat.cast_nonneg _
  refine ⟨?_, ?_⟩
  · rw [hqφ, hq1, withTopInt_nsmul_coe, WithTop.coe_le_coe]
    have h3 : (G.tauMult : ℝ) * (t * qφ) ≤ t * q1 := le_trans (mul_le_mul_of_nonneg_left hwa1 hmr.le) hb
    have h4 : t * ((G.tauMult : ℝ) * qφ) ≤ t * q1 := by linarith
    have h5 := le_of_mul_le_mul_left h4 ht
    exact_mod_cast h5
  · rw [hqφ', hq1, withTopInt_nsmul_coe, withTopInt_nsmul_coe, WithTop.coe_le_coe]
    have h3 : (G.tauMult : ℝ) * (t * qφ') ≤ G.twistExp * (t * q1) := by
      have := mul_le_mul_of_nonneg_left hwa2 hmr.le
      have h6 := mul_le_mul_of_nonneg_left hb hMr
      nlinarith
    have h4 : t * ((G.tauMult : ℝ) * qφ') ≤ t * ((G.twistExp : ℝ) * q1) := by linarith
    have h5 := le_of_mul_le_mul_left h4 ht
    exact_mod_cast h5

end step2

end Foliation.Curves.GlobalStep
