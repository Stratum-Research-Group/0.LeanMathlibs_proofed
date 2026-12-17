import Foliation.AllRanks.Local.TowerCharts.BlowupWithoutFrame
import Foliation.AllRanks.Local.TowerCharts.BlowupGlueFrame

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing Desingularization.LogRegularModels Compat.Torification Curves.GlobalStep

open TowerCharts in

theorem blowup_and_S_inf_K_withFrame {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [Field E] [Algebra k E] {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} (hV : D.IsValidWithoutGoodOrDensity n ρ)
    (hC : D.StandingConventions) (hR : C.IsOfRationalType) (h2 : IntegralPartEtaleRegular D C)
    {s' : ℕ} (AX : Fin s' → Subalgebra k D.K) (π : IdealSheaf k D.K)
    (W : Model k D.K) (β : IdealSheaf k D.K) (hF : Statement.RationalCharts.IsFrame (spaceOfAffineCharts AX) π W β) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K)
    (hL : IsLinkedToModel D W AK w) (hβR : C.FrameIdealInMonomialIdeal W β w) :
    (∃ W₁ : Model k D.K, (GradedVarietyWithBoundary.ofVariety W hF.2.1 β hF.2.2.1).IsModel W₁ ∧ ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧
      ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) ∧
      ∃ JA : IdealSheaf k D.K, IsCoherentIdeal (spec AK) JA ∧ {R ∈ W₁ | ∃ R₀ ∈ spec AK, Dominates R R₀} = normalizedBlowup (spec AK) JA ∧
        (∀ R₀ ∈ spec AK, w.HasCenter R₀ → ∃ b : Fin C.r → ℕ, (∀ f ∈ JA R₀, ∃ g ∈ C.S, (f : E) = C.monomial b * g) ∧
          C.monomial b ∈ (Submodule.span C.S ((fun f : D.K => (f : E)) '' JA R₀) : Set E)) ∧
        ∀ h ∈ y₁, ∃ f ∈ AK, ∃ g ∈ AK, g ≠ 0 ∧ h = f / g ∧ C.IsUnitMulMonomial ((g : D.K) : E)) ∧
    ∀ O₁ : Subalgebra k E, (O₁ : Set E) = (C.S : Set E) ∩ D.K →
      C.S = RationalChart.localizationAway ((integralClosure O₁ E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra)
        C.maximalIdealSet := by
  classical
  have := perfectBaseField_of_charZero' k
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  obtain ⟨hAKc, hAW, hcen, hAeq, -, hnorm⟩ := hL
  have hW : IsNormalVariety W := hF.2.1
  have hβ : IsCoherentIdeal W β := hF.2.2.1
  let ι : D.K →ₐ[k] E := D.K.val
  have hAmap : AK.map ι = D.A := hAeq.symm

  let αf : E → E := fun c => if h : ∃ α s, IsIntegralDivUnitMonomial C c α s then h.choose else 0
  let sf : E → E := fun c => if h : ∃ α s, IsIntegralDivUnitMonomial C c α s then h.choose_spec.choose else 0
  have hH3 : ∀ c ∈ rationalChartCoordSet C, IsIntegralDivUnitMonomial C c (αf c) (sf c) := by
    intro c hc
    have hex := exists_isIntegralDivUnitMonomial_of_mem_rationalChartCoordSet hV hC hR (c := c) hc
    simp only [αf, sf, dif_pos hex]
    exact hex.choose_spec.choose_spec

  let wv : E → ℝ := fun z => ‖C.epsExtended z‖
  have hwv : ∀ a ∈ AK, wv (ι a) = w.v a := by
    intro a ha
    have haA : ι a ∈ D.A := by rw [← hAmap]; exact ⟨a, ha, rfl⟩
    have haR : ι a ∈ C.R := A_le_R_of_isChart hCh haA
    show ‖C.epsExtended (ι a)‖ = w.v a
    rw [epsExtended_eq_eps_of_mem haR, hCh.toAmbient_A ⟨_, haA⟩ haR, hnorm ⟨_, haA⟩ a.2]
    rfl
  have hS_loc := isLocalRing_S (C := C) hCh.isHenselizationAtOrigin
  have hHyp : Curves.LocalToGlobal.GaloisChartHypotheses D.A wv (Fin.elim0 : Fin 0 → E) C.chartGaloisExtension C.S (rationalChartCoordSet C) C.xPrimeE αf sf := by
    refine ⟨ktil_finiteDimensional hV hA hB, ktil_isGalois hV hA hB hS4, hS_loc, fun z hz => hz.2, exists_div_S_of_mem_Ktil hV hR,
      fun c hc => mem_S_of_mem_rationalChartCoordSet hV hR hc, fun i => vars_mem_rationalChartCoordSet (.inl i), isIntegrallyClosed_S hV hR,
      fun x hx => mem_S_of_mem_Ktil_of_isIntegral hV hR hx.1 hx.2, eqFractionsIntegralOverCoordsOfConcl2 _ _ _ D n ρ C hV hR h2,
      fun c hc => hH3 c hc, fun σ c hc => autImageInSOrInverse_of_mem_rationalChartCoordSet hV hR σ hc (hH3 c hc), fun j => j.elim0, wv, ?_, ?_, ?_, ?_,
      fun a _ => rfl⟩
    · show ‖C.epsExtended 1‖ = 1
      rw [epsExtended_eq_eps_of_mem C.R.one_mem]
      have : (⟨1, C.R.one_mem⟩ : C.R) = 1 := rfl
      rw [this, map_one, norm_one]
    · intro a ha
      exact ⟨norm_nonneg _, by show ‖C.epsExtended a‖ ≤ 1; rw [epsExtended_eq_eps_of_mem ha.1]; exact hCh.norm_toAmbient_le_one _⟩
    · intro a ha b hb
      show ‖C.epsExtended (a * b)‖ = ‖C.epsExtended a‖ * ‖C.epsExtended b‖ ∧ ‖C.epsExtended (a + b)‖ ≤ max ‖C.epsExtended a‖ ‖C.epsExtended b‖
      rw [epsExtended_eq_eps_of_mem (C.R.mul_mem ha.1 hb.1), epsExtended_eq_eps_of_mem (C.R.add_mem ha.1 hb.1), epsExtended_eq_eps_of_mem ha.1,
        epsExtended_eq_eps_of_mem hb.1]
      have e1 : (⟨a * b, C.R.mul_mem ha.1 hb.1⟩ : C.R) = ⟨a, ha.1⟩ * ⟨b, hb.1⟩ := rfl
      have e2 : (⟨a + b, C.R.add_mem ha.1 hb.1⟩ : C.R) = ⟨a, ha.1⟩ + ⟨b, hb.1⟩ := rfl
      rw [e1, e2, map_mul, map_add, norm_mul]
      exact ⟨rfl, IsUltrametricDist.norm_add_le_max _ _⟩
    · intro a ha hnu
      show ‖C.epsExtended a‖ < 1
      rw [epsExtended_eq_eps_of_mem ha.1]
      apply (hCh.not_isUnit_iff_norm_toAmbient_lt_one _).1
      intro hu
      rcases hnu with h0 | hinv
      · exact hu.ne_zero (Subtype.ext h0)
      · exact hinv (inv_mem_S_of_isUnit_R ha hu)
  rw [← hAmap] at hHyp
  have h5' : ∀ c ∈ rationalChartCoordSet C, wv (sf c) ≠ 0 := by
    intro c hc
    have hsm := isUnitMulMonomial_of_isIntegralDivUnitMonomial (hH3 c hc)
    have hsR := isUnitMulMonomial_mem_R hsm
    show ‖C.epsExtended (sf c)‖ ≠ 0
    rw [epsExtended_eq_eps_of_mem hsR, norm_ne_zero_iff]
    exact eps_ne_zero_of_isUnitMulMonomial hA hsR hsm
  have hB5 : ∀ g ∈ AK, (∀ R ∈ spec AK, g ∈ β R) → ∃ c ∈ C.S, ((g : D.K) : E) = (∏ i, C.xPrimeE i) * c := by
    intro g hgA hgβ
    obtain ⟨R₀, hR₀, hcR₀⟩ := hcen
    obtain ⟨c, hc⟩ := hβR R₀ (hAW hR₀) hcR₀ g (hgβ R₀ hR₀)
    have hx0 : (∏ i, C.xPrimeE i) ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => xPrimeE_ne_zero hA i)
    have hcK : (c : E) ∈ C.chartGaloisExtension := by
      have : (c : E) = ((g : D.K) : E) / ∏ i, C.xPrimeE i := by rw [hc, mul_div_cancel_left₀ _ hx0]
      rw [this]
      exact C.chartGaloisExtension.div_mem (mem_Ktil_of_mem_K g.2) (C.chartGaloisExtension.toSubfield.prod_mem (fun i _ => xPrimeE_mem_Ktil i))
    exact ⟨c, ⟨c.2, hcK⟩, hc⟩
  have hKf : ∀ x : E, x ∈ D.K ↔ ∃ a : D.K, ι a = x := fun x =>
    ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  obtain ⟨SA, J, hSAfin, hSAA, hJidl, hJβ, hJeq, hc1, hc2, ⟨u, e, hu, hu0, hui, hgen, hmon⟩, hO1, hsl⟩ :=
    normalizedBlowup_glue_frame FrameFreeCharts.normalizedBlowupDescends W hW β hβ w AK hAKc hAW hcen ι D.K hKf hV.isAlgClosed hV.isAlgebraic wv hwv
      C.chartGaloisExtension C.S (rationalChartCoordSet C) C.xPrimeE αf sf hHyp h5' hB5
  have hy₁ : ((Statement.mapToExtension D.K (C.S.comap ι)) : Set E) = (C.S : Set E) ∩ D.K := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨hx, x.2⟩
    · rintro ⟨hz, hzK⟩; exact ⟨⟨z, hzK⟩, hz, rfl⟩

  have hTS : ∀ O₁ : Subalgebra k E, (O₁ : Set E) = (C.S : Set E) ∩ D.K → ∀ x ∈ C.chartGaloisExtension, IsIntegral O₁ x →
      x ∈ C.S := by
    intro O₁ hO₁ x hxK hxi
    haveI := isIntegrallyClosed_S hV hR
    have hle : O₁ ≤ C.S := fun z hz => by
      have : z ∈ (O₁ : Set E) := hz
      rw [hO₁] at this; exact this.1
    exact Curves.LocalToGlobal.mem_of_isIntegral_of_isIntegrallyClosed C.S (exists_div_S_of_mem_Ktil hV hR x hxK) (isIntegral_of_subalgebra_le hle hxi)
  have hJA : IsCoherentIdeal (spec AK) J := by
    intro A' hA' hsub
    exact hJidl A' hA' (hsub.trans hAW)
  have hopen : IsOpenSubspace (spec AK) W := ⟨hAW, fun R hR => ⟨AK, hAKc, hR, subset_rfl⟩⟩
  have hres := ((Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizedBlowupChartDescription k).res hW hJidl hopen).1
  have hQ : (GradedVarietyWithBoundary.ofVariety W hW β hβ).IsAdmissibleIdeal W J := by
    refine ⟨hJidl, trivialGrading_isInvariantIdeal hJidl, fun R hR => ?_⟩
    show pullback W β R ⊆ radical R (J R)
    rw [(Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.idealSheafAxioms k).pull_self hW hβ hR]
    exact hJβ R hR
  refine ⟨⟨normalizedBlowup W J, ⟨J, hQ, rfl⟩, C.S.comap ι, hc1, hc2, hy₁, J, hJA, hres.symm, ?_, ?_⟩, ?_⟩
  · intro R₀ hR₀ hcR₀
    have hR₀S := centre_le_S hV hR hAeq hnorm hR₀ hcR₀
    refine ⟨e, ?_, ?_⟩
    · intro f hf
      rw [hJeq R₀ hR₀] at hf

      have key : ∀ f ∈ (Submodule.span R₀ SA : Set D.K), ∃ g ∈ C.S, (f : E) = C.monomial e * g := by
        intro f hf
        induction hf using Submodule.span_induction with
        | mem x hx =>
          obtain ⟨g, hg, hgx⟩ := hgen x hx
          refine ⟨g * u, C.S.mul_mem hg hu, ?_⟩
          rw [show ((x : D.K) : E) = ι x from rfl, hgx]
          simp only [RationalChart.monomial, RationalChart.xPrimeE]; ring
        | zero => exact ⟨0, C.S.zero_mem, by simp⟩
        | add x y _ _ hx hy =>
          obtain ⟨g, hg, hgx⟩ := hx
          obtain ⟨g', hg', hgy⟩ := hy
          exact ⟨g + g', C.S.add_mem hg hg', by push_cast; rw [hgx, hgy]; ring⟩
        | smul c x _ hx =>
          obtain ⟨g, hg, hgx⟩ := hx
          refine ⟨((c : D.K) : E) * g, C.S.mul_mem (hR₀S _ c.2) hg, ?_⟩
          have : ((c • x : D.K) : E) = ((c : D.K) : E) * (x : E) := rfl
          rw [this, hgx]; ring
      exact key f hf
    · have hxm : C.monomial e = u⁻¹ * (u * ∏ i, C.xPrimeE i ^ e i) := by
        rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]; rfl
      rw [hxm]
      refine Submodule.smul_mem (Submodule.span C.S ((fun f : D.K => (f : E)) '' J R₀)) (⟨u⁻¹, hui⟩ : C.S) ?_
      refine Submodule.span_mono ?_ hmon
      rintro _ ⟨a, ha, rfl⟩
      refine ⟨a, ?_, rfl⟩
      rw [hJeq R₀ hR₀]
      exact Submodule.subset_span ha
  · intro h hh
    obtain ⟨f, hf, g, hg, hg0, hfg, u', e', hu', hu0', hui', hgu⟩ := hO1 h hh
    exact ⟨f, hf, g, hg, hg0, hfg, ⟨u', hu'.1⟩,
      IsUnit.of_mul_eq_one ⟨u'⁻¹, hui'.1⟩ (Subtype.ext (mul_inv_cancel₀ hu0')), e', hgu⟩
  ·
    intro O₁ hO₁
    have hOeq : (C.S.comap ι).map ι = O₁ := SetLike.coe_injective (by rw [hO₁]; exact hy₁)
    rw [hOeq] at hsl
    apply le_antisymm
    · intro z hz
      obtain ⟨a, b, haK, hai, hbK, hbi, hb0, hbinv, rfl⟩ := hsl z hz
      have hbS := hTS O₁ hO₁ b hbK hbi
      apply Algebra.subset_adjoin
      refine ⟨a, ⟨hai, haK⟩, b, ⟨hbi, hbK⟩, ?_, rfl⟩
      rintro ⟨hbR, hnu⟩
      exact hnu (IsUnit.of_mul_eq_one ⟨b⁻¹, hbinv.1⟩ (Subtype.ext (mul_inv_cancel₀ hb0)))
    · refine Algebra.adjoin_le ?_
      rintro _ ⟨a, ⟨hai, haK⟩, b, ⟨hbi, hbK⟩, hbm, rfl⟩
      have haS := hTS O₁ hO₁ a haK hai
      have hbS := hTS O₁ hO₁ b hbK hbi
      have hbu : IsUnit (⟨b, hbS.1⟩ : C.R) := by by_contra hnu; exact hbm ⟨hbS.1, hnu⟩
      rw [div_eq_mul_inv]
      exact C.S.mul_mem haS (inv_mem_S_of_isUnit_R hbS hbu)

theorem chartConclusionsHoldWithFrame_of_localEtaleStructure (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) (h6 : NormalizedPartWeakDataHolds.{u}) (n ρ : ℕ) : Statement.ChartConclusionsHoldWithFrame.{u} n ρ := by
  intro k Ω E _ _ _ _ _ _ _ D hV hC C hR s' AX _ _ π _ W β hF AK w _ hL hβR
  have hH : RationalChartSetting n ρ D C := ⟨hV, hC, hR⟩
  obtain ⟨⟨hfd, hgal⟩, hfrac, hact⟩ := galoisTowerAndAction_of_rationalChartSetting hH
  have h2 := rationalChartLocalStructure_of_indEtaleStructure hL2 k Ω E D n ρ C hH
  have h5 := inertiaFixingBoundaryTrivialHolds_of_localEtaleStructure hL2 k Ω E D n ρ C hH
  obtain ⟨hbl, hsl⟩ := blowup_and_S_inf_K_withFrame hV hC hR h2 AX π W β hF AK w hL hβR
  obtain ⟨hSeq, hSet, hSreg, hRind, hmS⟩ := h2
  exact
    { isGalois := ⟨hfd, hgal⟩
      mem_fractions := hfrac
      action := hact
      S_eq := hSeq
      S_essentiallyEtale := hSet
      S_isRegular := hSreg
      R_indEtale := hRind
      maximalIdeal_generated := hmS
      blowup := hbl
      inertia := h5
      Sn_isWeakKummerData := fun y₁ _ hy₁ => h6 k Ω E D n ρ C hH (Statement.mapToExtension D.K y₁) hy₁ (hsl _ hy₁) }

end Foliation.AllRanks.Local.TowerCharts
