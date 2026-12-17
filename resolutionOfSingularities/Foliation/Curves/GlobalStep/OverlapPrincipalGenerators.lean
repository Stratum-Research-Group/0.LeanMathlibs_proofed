import Foliation.Curves.GlobalStep.OverlapValuativeBounds

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_singleton {R R' : Subalgebra k K} (_h : R ≤ R') {S : Set K} {g : K} (hS : S ⊆ spanIn R' {g}) :
    spanIn R' S ⊆ spanIn R' {g} := by
  unfold spanIn at hS ⊢
  intro x hx
  rw [SetLike.mem_coe] at hx ⊢
  exact Submodule.span_le.2 hS hx

theorem spanIn_singleton_pow_eq {R : Subalgebra k K} {x y : K} (h : spanIn R {x} = spanIn R {y}) (n : ℕ) :
    spanIn R {x ^ n} = spanIn R {y ^ n} := by
  have hx : x ∈ spanIn R {y} := h ▸ Submodule.subset_span (Set.mem_singleton x)
  have hy : y ∈ spanIn R {x} := h ▸ Submodule.subset_span (Set.mem_singleton y)
  rw [GluingBlowupData.mem_spanIn_singleton] at hx hy
  obtain ⟨a, ha, rfl⟩ := hx
  obtain ⟨b, hb, hb'⟩ := hy
  apply Set.Subset.antisymm
  · apply spanIn_subset_spanIn_singleton le_rfl
    rintro z rfl
    rw [GluingBlowupData.mem_spanIn_singleton]
    exact ⟨a ^ n, R.pow_mem ha n, mul_pow a y n⟩
  · apply spanIn_subset_spanIn_singleton le_rfl
    rintro z rfl
    rw [GluingBlowupData.mem_spanIn_singleton]
    refine ⟨b ^ n, R.pow_mem hb n, ?_⟩
    rw [← mul_pow, ← hb']

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem exists_generators_on_overlap (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β) {R₀ R' : Subalgebra k K}
    (hR₀ : R₀ ∈ G.blowupData.pairData.chiNonnegPart₀ ∩ G.blowupData.pairData.psiGePart 3) (hR' : R' ∈ G.blowupData.mergeBlowup) (hd : Dominates R' R₀) :
    ∃ φ : K, φ ≠ 0 ∧ pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre R' = spanIn R' {φ} ∧ ∀ e : K, G.deltaDiffIdeal R' = spanIn R' {e} →
      pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R' = spanIn R' {e * φ ^ G.twistExp} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.tauBracket R' = spanIn R' {φ ^ G.tauMult} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.twistedTauBracket R' = spanIn R' {(e * φ ^ G.twistExp) ^ G.tauMult} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R' = spanIn R' {φ ^ G.tauMult} ∧
      pullback G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R' = spanIn R' {(e * φ ^ G.twistExp) ^ G.tauMult} := by
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨hVχv, hV01v, hOv, hV01W, hV₀v, hVχW⟩ := overlap_isVariety_and_over hX hF G.blowupData hR'
  have hRl : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hV01v hR'
  have hR₀V : R₀ ∈ G.blowupData.pairData.structureSpace₀ := GluingDivisorData.chiNonnegPart₀_subset_structureSpace₀ _ hR₀.1
  have hdd : ∃ R ∈ G.blowupData.pairData.chiNonnegPart₀, Dominates R' R := ⟨R₀, hR₀.1, hd⟩
  obtain ⟨haI, hacos, hanbl, -⟩ := G.blowupData.mergeBlowupIsNormalizedBlowupOfChiPart
  have hV01eq : G.blowupData.mergeBlowup = normalizedBlowup G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre := hanbl.symm
  have hnv := (ChartProperties.normalizedBlowupChartDescription k).var hVχv haI
  have hpa : IsPrincipalAt (pullback G.blowupData.pairData.chiNonnegPart₀ G.blowupData.mergeCentre) R' := by
    have := hR'; rw [hV01eq] at this; exact hnv.2.2.1 R' this
  have heff := pow_div_pow_mem_on_overlap hX hF G hR₀ hR' hd
  obtain ⟨φ, hφ0, hφ, haT⟩ := exists_generator_pull_twistedBracket_le_pow hX hF G haI hacos G.isTwistedBracketPower_centre hR₀.1 hR' hd hpa heff
  refine ⟨φ, hφ0, hφ, fun e he => ?_⟩
  obtain ⟨hM0, haPI, haPpull, -, haPcos⟩ := G.twistedPowIdeal_spec
  have hpa' : pullback G.blowupData.pairData.chiNonnegPart₀ (G.blowupData.twistedPowIdeal G.deltaDiffIdeal G.twistExp) R' = spanIn R' {e * φ ^ G.twistExp} := by
    rw [haPpull R' hR']
    exact mulIdeal_eq_spanIn_mul_of_principal he (IdealExtension.powIdeal_eq_spanIn_pow hφ G.twistExp)
  obtain ⟨φ', hφ'0, hφ', haTp⟩ := exists_generator_pull_twistedBracket_le_pow hX hF G haPI haPcos G.isTwistedBracketPower_twisted hR₀.1 hR' hd ⟨_, hpa'⟩ heff
  have hφφ' : spanIn R' {φ' ^ G.tauMult} = spanIn R' {(e * φ ^ G.twistExp) ^ G.tauMult} :=
    spanIn_singleton_pow_eq (hφ'.symm.trans hpa') G.tauMult
  rw [hφφ'] at haTp

  have hpow : ∀ c cT : IdealSheaf k K, (∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, powIdeal c G.tauMult R ⊆ cT R) → ∀ g : K,
      pullback G.blowupData.pairData.chiNonnegPart₀ c R' = spanIn R' {g} → cT R₀ ⊆ spanIn R' {g ^ G.tauMult} →
      pullback G.blowupData.pairData.chiNonnegPart₀ cT R' = spanIn R' {g ^ G.tauMult} := by
    intro c cT hsub g hg hcT
    apply Set.Subset.antisymm
    · rw [pull_eq_spanIn hVχv cT hR₀.1 hRl hd]
      exact spanIn_subset_spanIn_singleton le_rfl hcT
    · have h1 : pullback G.blowupData.pairData.chiNonnegPart₀ (powIdeal c G.tauMult) R' = spanIn R' {g ^ G.tauMult} := by
        rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := c) (J := c) hVχv hRl hdd).2.2 G.tauMult]
        exact IdealExtension.powIdeal_eq_spanIn_pow hg G.tauMult
      rw [← h1, pull_eq_spanIn hVχv _ hR₀.1 hRl hd, pull_eq_spanIn hVχv _ hR₀.1 hRl hd]
      unfold spanIn
      exact Submodule.span_mono (hsub R₀ hR₀.1)
  have hT := hpow G.blowupData.mergeCentre G.tauBracket G.isTwistedBracketPower_centre.2.1 φ hφ haT
  have hTp := hpow _ G.twistedTauBracket G.isTwistedBracketPower_twisted.2.1 _ hpa' haTp

  obtain ⟨bg, hbg⟩ := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.1 R₀ hR₀V
  have hbg0 : bg ≠ 0 := coherentIdeal_generator_ne_zero hV₀v (GluingDivisorData.isCoherentIdeal_Ib G) hR₀V hbg
  have hbgR : bg ∈ R₀ := ((ChartProperties.idealSheafAxioms k).at_pt (isOpenIn_self hV₀v) (GluingDivisorData.isCoherentIdeal_Ib G) hR₀V).1
    (hbg ▸ mem_spanIn_singleton_self R₀ bg)
  have hC₁ : (0 : ℝ) < G.centreValBound := by exact_mod_cast G.centreVal_le.1
  have hvb : ∀ w : AnalyticFrameLocus W β, w.pt.R = ⊤ → w.pt.HasCenter R₀ →
      (G.tauMult : ℝ) * (2 * G.centreValBound) ≤ - Real.log (w.pt.v bg) := by
    intro w hwt hc
    have hwb := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.2.2 w ⟨R₀, hR₀V, hc⟩
    have hnb : idealNorm G.blowupData.pairData.structureSpace₀ G.bIdeal w.pt = w.pt.v bg := by
      obtain ⟨⟨g, hg, hgv⟩, -⟩ := (ChartProperties.valuationPointAxioms k).norm (J := G.bIdeal) hV₀v hR₀V hc (Set.finite_singleton bg)
        (Set.singleton_nonempty bg) (Set.singleton_subset_iff.2 hbgR) hbg
      rw [Set.mem_singleton_iff.1 hg] at hgv; exact hgv
    unfold negLogIdealNorm at hwb
    rw [hnb] at hwb
    rw [hwb]
    have hψ3 : (3 : ℝ) ≤ G.blowupData.pairData.ψ w := by
      have := le_psi_of_centre_mem_superlevel hX hF G.blowupData.pairData three_mem_psiThresholds hR₀.2 w hc
      exact_mod_cast this
    have hmax : (2 : ℝ) ≤ max 0 (G.blowupData.pairData.ψ w - 1) := le_max_of_le_right (by linarith)
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    have h3 : G.centreValBound * 2 ≤ G.centreValBound * max 0 (G.blowupData.pairData.ψ w - 1) := mul_le_mul_of_nonneg_left hmax hC₁.le
    have h4 := mul_le_mul_of_nonneg_left h3 hmr
    linarith
  have hb1 : bg / φ ^ G.tauMult ∈ R' := by
    refine div_pow_mem_of_negLogIdealNorm_ge hX hF G haI hacos (K₁ := G.centreValBound) (fun w hw => (G.centreVal_le.2 w hw).1) hR₀.1 hR' hd hφ hbg0 hbgR
      (fun w hwt hc => ?_)
    have := hvb w hwt hc
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    nlinarith
  have hb2 : bg ^ G.twistExp / (e * φ ^ G.twistExp) ^ G.tauMult ∈ R' := by
    refine div_pow_mem_of_negLogIdealNorm_ge hX hF G haPI haPcos (K₁ := G.twistExp * G.centreValBound) (fun w hw => (G.centreVal_le.2 w hw).2) hR₀.1 hR' hd hpa'
      (pow_ne_zero _ hbg0) (R₀.pow_mem hbgR _) (fun w hwt hc => ?_)
    have := hvb w hwt hc
    rw [pt_v_pow w.pt hwt, Real.log_pow]
    have hmr : (0 : ℝ) ≤ G.tauMult := Nat.cast_nonneg _
    have hMr : (1 : ℝ) ≤ G.twistExp := by exact_mod_cast hM0
    have h5 : (G.twistExp : ℝ) * (G.tauMult * (2 * G.centreValBound)) ≤ G.twistExp * (-Real.log (w.pt.v bg)) :=
      mul_le_mul_of_nonneg_left this (by linarith)
    have h6 : (0 : ℝ) ≤ G.tauMult * G.twistExp * G.centreValBound := mul_nonneg (mul_nonneg hmr (by linarith)) hC₁.le
    nlinarith

  have hc : ∀ (cT J : IdealSheaf k K) (g x : K), pullback G.blowupData.pairData.chiNonnegPart₀ cT R' = spanIn R' {g} → J R₀ = spanIn R₀ {x} →
      x / g ∈ R' → g ≠ 0 → pullback G.blowupData.pairData.chiNonnegPart₀ (addIdeal cT J) R' = spanIn R' {g} := by
    intro cT J g x hcT hJ hx hg0
    rw [((ChartProperties.idealSheafAxioms k).pull_ops (I := cT) (J := J) hVχv hRl hdd).2.1]
    show spanIn R' (pullback G.blowupData.pairData.chiNonnegPart₀ cT R' ∪ pullback G.blowupData.pairData.chiNonnegPart₀ J R') = _
    rw [hcT, pull_eq_spanIn hVχv J hR₀.1 hRl hd, hJ, Seeing.spanIn_spanIn_of_le hd.1]
    apply Set.Subset.antisymm
    · apply spanIn_subset_spanIn_singleton le_rfl
      rintro y (hy | hy)
      · exact hy
      · rw [GluingBlowupData.mem_spanIn_singleton] at hy ⊢
        obtain ⟨r, hr, rfl⟩ := hy
        exact ⟨r * (x / g), R'.mul_mem hr hx, by field_simp⟩
    · unfold spanIn
      exact Submodule.span_mono (fun z hz => Or.inl (Submodule.subset_span hz))
  have hc₁ : pullback G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal R' = spanIn R' {φ ^ G.tauMult} := hc _ _ _ bg hT hbg hb1 (pow_ne_zero _ hφ0)
  have he0 : e ≠ 0 := coherentIdeal_generator_ne_zero hV01v G.isDeltaDiffIdeal.2.1 hR' he
  have hc₂ : pullback G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal R' = spanIn R' {(e * φ ^ G.twistExp) ^ G.tauMult} :=
    hc _ _ _ (bg ^ G.twistExp) hTp (IdealExtension.powIdeal_eq_spanIn_pow hbg G.twistExp) hb2 (pow_ne_zero _ (mul_ne_zero he0 (pow_ne_zero _ hφ0)))
  exact ⟨hpa', hT, hTp, hc₁, hc₂⟩

end

end Foliation.Curves.GlobalStep
