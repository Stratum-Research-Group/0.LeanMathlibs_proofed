import Foliation.AllRanks.Local.TowerCharts.IntegralPartIsLocalizedNormalization
import Foliation.AllRanks.Local.TowerCharts.BlowupGlueNoFrame
import Foliation.AllRanks.Local.TowerCharts.InertiaTrivialOnKtilde
import Foliation.AllRanks.Local.FrameFreeCharts.BlowupDescent

universe u

namespace Foliation.AllRanks.Local.TowerCharts

open Statement.RationalCharts IsLocalRing Desingularization.LogRegularModels Compat.Torification

section

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]
variable {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D}

theorem mem_rationalChartCoordSet_cases {c : E} (hc : c ∈ (rationalChartCoordSet C : Set E)) :
    (∃ j, c = C.transcendenceBasis j) ∨ (∃ i, c = C.xPrimeE i) ∨ (∃ i, c = C.sigmaE i) ∨ (∃ p, c = C.uE p) := by
  classical
  simp only [rationalChartCoordSet, Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hc
  rcases hc with ⟨j, rfl⟩ | ⟨v, rfl⟩
  · exact Or.inl ⟨j, rfl⟩
  · rcases v with i | i | p
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨p, rfl⟩))

theorem exists_isIntegralDivUnitMonomial_of_mem_rationalChartCoordSet [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hC : D.StandingConventions) (hR : C.IsOfRationalType) {c : E}
    (hc : c ∈ (rationalChartCoordSet C : Set E)) : ∃ α s, IsIntegralDivUnitMonomial C c α s := by
  rcases mem_rationalChartCoordSet_cases hc with ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩
  · exact exists_isIntegralDivUnitMonomial_tt hV hR j
  · exact exists_isIntegralDivUnitMonomial_xPrimeE hV hR i
  · exact exists_isIntegralDivUnitMonomial_sigmaE hV hC hR i
  · exact exists_isIntegralDivUnitMonomial_uE hV hR p

theorem autImageInSOrInverse_of_mem_rationalChartCoordSet [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) (σ : E ≃ₐ[D.K] E) {c α s : E}
    (hc : c ∈ (rationalChartCoordSet C : Set E)) (h3 : IsIntegralDivUnitMonomial C c α s) : AutImageInSOrInverse C σ c α := by
  rcases mem_rationalChartCoordSet_cases hc with ⟨j, rfl⟩ | ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨p, rfl⟩
  · exact autImageInSOrInverse_tt hV hR σ j α
  · exact autImageInSOrInverse_xPrimeE hR σ i α
  · exact autImageInSOrInverse_sigmaE hV hR σ i α
  · exact autImageInSOrInverse_uE hV hR σ p h3

theorem isUnitMulMonomial_of_isIntegralDivUnitMonomial {c α s : E} (h3 : IsIntegralDivUnitMonomial C c α s) : C.IsUnitMulMonomial s := by
  obtain ⟨-, -, -, -, u, e, hu, hu0, hui, hse⟩ := h3
  exact ⟨⟨u, hu.1⟩, IsUnit.of_mul_eq_one ⟨u⁻¹, hui.1⟩ (Subtype.ext (mul_inv_cancel₀ hu0)), e, hse⟩

theorem epsExtended_eq_eps_of_mem {z : E} (hz : z ∈ C.R) : C.epsExtended z = C.toAmbient ⟨z, hz⟩ := by
  simp only [RationalChart.epsExtended, dif_pos hz]

theorem centre_le_S [CharZero k] (hV : D.IsValidWithoutGoodOrDensity n ρ) (hR : C.IsOfRationalType) {AK : Subalgebra k D.K}
    {w : SeminormPoint k D.K} (hAeq : D.A = Statement.mapToExtension D.K AK) (hnorm : ∀ (a : D.A) (h : (a : E) ∈ D.K), ‖D.ρ a‖ = w.v ⟨a, h⟩)
    {R₀ : Subalgebra k D.K} (hR₀ : R₀ ∈ spec AK) (hc : w.HasCenter R₀) : ∀ x ∈ R₀, (x : E) ∈ C.S := by
  obtain ⟨p, hp, rfl⟩ := hR₀
  have hAS : ∀ a ∈ AK, ((a : D.K) : E) ∈ C.S := fun a ha =>
    mem_S_of_mem_A hV hR (by rw [hAeq]; exact ⟨a, ha, rfl⟩)
  let T : Subalgebra k D.K := C.S.comap D.K.val
  have hle : Desingularization.LogRegularModels.localizationAt AK p ≤ T := by
    refine Algebra.adjoin_le ?_
    rintro z (hz | ⟨b, hb, rfl⟩)
    · exact hAS z hz
    ·
      have hbU : IsUnitIn (Desingularization.LogRegularModels.localizationAt AK p) (b : D.K) := (Desingularization.SemistableReduction.BirationalAlgebra.AwaySubalgebras.isUnitIn_localizationAt_iff hp b).2 hb
      have hbR₀ : (b : D.K) ∈ Desingularization.LogRegularModels.localizationAt AK p := hbU.1
      have hv1 : w.v (b : D.K) = 1 := by
        obtain ⟨hle1, hlt⟩ := hc.2 _ hbR₀
        exact le_antisymm hle1 (not_lt.1 (fun h => (hlt.1 h) hbU))
      have hbA : ((b : D.K) : E) ∈ D.A := by rw [hAeq]; exact ⟨b, b.2, rfl⟩
      have hbS := mem_S_of_mem_A hV hR hbA
      have hnb := hnorm ⟨_, hbA⟩ (b : D.K).2
      have hbR : ((b : D.K) : E) ∈ C.R := hbS.1
      have hε := hR.1.toAmbient_A ⟨_, hbA⟩ hbR
      have hn1 : ‖C.toAmbient ⟨_, hbR⟩‖ = 1 := by
        rw [hε, hnb]; convert hv1
      have hu : IsUnit (⟨_, hbR⟩ : C.R) := by
        by_contra hnu; have := (hR.1.not_isUnit_iff_norm_toAmbient_lt_one _).1 hnu; rw [hn1] at this; exact lt_irrefl _ this
      show (((b : D.K)⁻¹ : D.K) : E) ∈ C.S
      rw [IntermediateField.coe_inv]
      exact inv_mem_S_of_isUnit_R hbS hu
  intro x hx
  exact hle hx

end

open TowerCharts in

theorem blowup_and_S_inf_K_withoutFrame {k Ω E : Type u} [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω]
    [Algebra k Ω] [Field E] [Algebra k E] {D : UniformizationData k Ω E} {n ρ : ℕ} {C : RationalChart D} (hV : D.IsValidWithoutGoodOrDensity n ρ)
    (hC : D.StandingConventions) (hR : C.IsOfRationalType) (h2 : IntegralPartEtaleRegular D C) (AK : Subalgebra k D.K) (w : SeminormPoint k D.K)
    (hL : IsLinkedToModel D (spec AK) AK w) :
    (∃ W₁ : Model k D.K, (∃ J : IdealSheaf k D.K, IsCoherentIdeal (spec AK) J ∧ W₁ = normalizedBlowup (spec AK) J) ∧ ∃ y₁ ∈ W₁, w.HasCenter y₁ ∧
      ((Statement.mapToExtension D.K y₁ : Set E) = (C.S : Set E) ∩ D.K) ∧
      ∃ JA : IdealSheaf k D.K, IsCoherentIdeal (spec AK) JA ∧ {R ∈ W₁ | ∃ R₀ ∈ spec AK, Dominates R R₀} = normalizedBlowup (spec AK) JA ∧
        (∀ R₀ ∈ spec AK, w.HasCenter R₀ → ∃ b : Fin C.r → ℕ, (∀ f ∈ JA R₀, ∃ g ∈ C.S, (f : E) = C.monomial b * g) ∧
          C.monomial b ∈ (Submodule.span C.S ((fun f : D.K => (f : E)) '' JA R₀) : Set E)) ∧
        ∀ h ∈ y₁, ∃ f ∈ AK, ∃ g ∈ AK, g ≠ 0 ∧ h = f / g ∧ C.IsUnitMulMonomial ((g : D.K) : E)) ∧
    ∀ O₁ : Subalgebra k E, (O₁ : Set E) = (C.S : Set E) ∩ D.K →
      C.S = RationalChart.localizationAway ((integralClosure O₁ E).restrictScalars k ⊓ (C.chartGaloisExtension.restrictScalars k).toSubalgebra)
        C.maximalIdealSet := by
  classical
  have := Curves.GlobalStep.perfectBaseField_of_charZero' k
  have hR' := hR
  obtain ⟨hCh, hA, hB, hQ, hS4⟩ := hR'
  obtain ⟨hAKc, -, hcen, hAeq, -, hnorm⟩ := hL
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
  have hW : IsNormalVariety (spec AK) := (Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k).spec_var hAKc
  have hKf : ∀ x : E, x ∈ D.K ↔ ∃ a : D.K, ι a = x := fun x =>
    ⟨fun h => ⟨⟨x, h⟩, rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.2⟩
  obtain ⟨SA, J, hSAfin, hSAA, hJidl, hJeq, hc1, hc2, ⟨u, e, hu, hu0, hui, hgen, hmon⟩, hO1, hsl⟩ :=
    normalizedBlowup_glue_noFrame FrameFreeCharts.normalizedBlowupDescends (spec AK) hW w AK hAKc subset_rfl hcen ι D.K hKf hV.isAlgClosed hV.isAlgebraic wv hwv
      C.chartGaloisExtension C.S (rationalChartCoordSet C) C.xPrimeE αf sf hHyp h5'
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
  refine ⟨⟨normalizedBlowup (spec AK) J, ⟨J, hJidl, rfl⟩, C.S.comap ι, hc1, hc2, hy₁, J, hJidl, ?_, ?_, ?_⟩, ?_⟩
  · ext R
    constructor
    · rintro ⟨hR, -⟩; exact hR
    · intro hR
      refine ⟨hR, ?_⟩
      obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
      exact ⟨R₀, hR₀, hd⟩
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

theorem chartConclusionsHoldWithoutFrame_of_localEtaleStructure (hL2 : GradedData.RationalChartIndEtaleOverPolynomial.{u}) (h6 : NormalizedPartWeakDataHolds.{u}) (n ρ : ℕ) :
    Statement.ChartConclusionsHoldWithoutFrame.{u} n ρ := by
  intro k Ω E _ _ _ _ _ _ _ D hV hC C hR AK w hL
  have hH : RationalChartSetting n ρ D C := ⟨hV, hC, hR⟩
  obtain ⟨⟨hfd, hgal⟩, hfrac, hact⟩ := galoisTowerAndAction_of_rationalChartSetting hH
  have h2 := rationalChartLocalStructure_of_indEtaleStructure hL2 k Ω E D n ρ C hH
  have h5 := inertiaFixingBoundaryTrivialHolds_of_localEtaleStructure hL2 k Ω E D n ρ C hH
  obtain ⟨hbl, hsl⟩ := blowup_and_S_inf_K_withoutFrame hV hC hR h2 AK w hL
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
