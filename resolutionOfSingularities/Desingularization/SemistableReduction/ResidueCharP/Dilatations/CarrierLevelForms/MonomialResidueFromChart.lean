import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueCharts
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.Basic
import Desingularization.SemistableReduction.LogChartAlgebra.LocalizationAndDomination
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mem_subalgebra_of_mem_span_of_subset {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {R : Subalgebra L.valuation.integer L.FormField} {S : Set L.FormField}
    (hS : S ⊆ R) {x : L.FormField} (hx : x ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) : x ∈ R := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact hS hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def]; exact R.mul_mem r.2 hy

theorem monomialResidueIsMonomial_of_residueChartSpec (hRC : ResidueChartSpec g) : MonomialResidueIsMonomial g := by
  classical
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ R' hR' R hb a ha hρa
  obtain ⟨hRY, hRξ, hdom⟩ := hb
  have hb : LiesOverLevelPoint Y ρ R' R := ⟨hRY, hRξ, hdom⟩
  have hlocR' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
    obtain ⟨R₃, -, hs⟩ := hR'
    exact (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs).1
  have huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R := fun R₂ h2 => (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).1 R' R₂ R hlocR' h2 hb
  have hImR : ∀ x : ξ, (x : L.FormField) ∈ R → ρ x ∈ R' := fun x hx => hdom.1 (Algebra.subset_adjoin ⟨x, hx, rfl⟩)
  obtain ⟨haR, ha0, hapi⟩ := ha
  refine ⟨hImR a haR, hρa, ?_⟩
  rw [VerticalResolutionHypotheses.residueIdeal_eq_spanIn_imageSet huq hb φ]
  obtain ⟨Ac, hAc, hRA, hAY⟩ := h.op.2 R hRY
  obtain ⟨S, -, hSA, -, hφS⟩ := h.phiI Ac hAc hAY
  have hAR : Ac ≤ R := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hRA
  have hφR : φ R ⊆ R := by
    rw [hφS R hRA]; exact fun x hx => mem_subalgebra_of_mem_span_of_subset (fun y hy => hAR (hSA hy)) hx
  obtain ⟨hgen, hgenφ⟩ := h.phiP R hRY
  have hgφ : hgen ∈ φ R := by rw [hgenφ]; exact Submodule.subset_span rfl
  have hhR : hgen ∈ R := hφR hgφ
  let hg : ξ := ⟨hgen, hRξ hhR⟩
  have key : ∃ n : ℕ, (ρ hg) ^ n ∈ Desingularization.LogRegularModels.spanIn R' {ρ a} := by
    let ra : R' := ⟨ρ a, hImR a haR⟩
    let rh : R' := ⟨ρ hg, hImR hg hhR⟩
    suffices hrad : rh ∈ (Ideal.span {ra}).radical by
      obtain ⟨n, hn⟩ := hrad
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hn
      refine ⟨n, Submodule.mem_span_singleton.2 ⟨c, ?_⟩⟩
      rw [Subalgebra.smul_def]
      have := congrArg Subtype.val hc
      simpa [ra, rh] using this
    by_contra hn
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf] at hn
    push_neg at hn
    obtain ⟨J, ⟨hJa, hJp⟩, hJh⟩ := hn
    let φR : R →+* R' := (ρ.comp (Subalgebra.inclusion hRξ).toRingHom).codRestrict R' (fun x => hImR _ x.2)
    let 𝔭 : Ideal R := Ideal.comap φR J
    have hp : 𝔭.IsPrime := Ideal.IsPrime.comap φR
    have haP : (⟨a, haR⟩ : R) ∈ 𝔭 := by
      show φR ⟨a, haR⟩ ∈ J
      exact hJa (Ideal.mem_span_singleton_self ra)
    have hhP : (⟨hgen, hhR⟩ : R) ∉ 𝔭 := hJh
    let R₄ := Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt R 𝔭
    have hR₄R : R₄ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec R := ⟨𝔭, hp, rfl⟩
    have hRR₄ : R ≤ R₄ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.le_of_mem_spec hR₄R
    have hR₄A : R₄ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec Ac := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_spec_trans hRA hR₄R
    have hR₄Y : R₄ ∈ Y := hAY hR₄A
    have hR₄ξ : R₄ ≤ ξ := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | ⟨b, hbP, rfl⟩)
      · exact hRξ hx
      · have hbξ : (b : L.FormField) ∈ ξ := hRξ b.2
        have hρb : ρ ⟨b, hbξ⟩ ≠ 0 := by
          intro h0
          apply hbP
          show φR b ∈ J
          have : φR b = 0 := Subtype.ext h0
          rw [this]; exact J.zero_mem
        have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (b : L.FormField) := by
          by_contra hnu
          exact hρb ((hρ.ker _).2 ⟨hbξ, hnu⟩)
        exact hbU.2.2
    have hhU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₄ hgen := by
      have := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp ⟨hgen, hhR⟩).not.1 hhP
      exact not_not.1 this
    have h1 : (1 : L.FormField) ∈ φ R₄ := by
      have hgφ4 : hgen ∈ φ R₄ := by
        rw [hφS R₄ hR₄A]
        rw [hφS R hRA] at hgφ
        exact Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_span_of_le hRR₄ hgφ
      have := Submodule.smul_mem (Submodule.span R₄ S) (⟨hgen⁻¹, hhU.2.2⟩ : R₄) (by rw [hφS R₄ hR₄A] at hgφ4; exact hgφ4)
      have e1 : (⟨hgen⁻¹, hhU.2.2⟩ : R₄) • hgen = (1 : L.FormField) := by
        rw [Subalgebra.smul_def]; exact inv_mul_cancel₀ hhU.2.1
      rw [e1] at this
      rw [hφS R₄ hR₄A]; exact this
    obtain ⟨-, hcut⟩ := h.mem_good_and_cut_of_one_mem_boundary R₄ hR₄Y hR₄ξ h1
    have hmono : (a : L.FormField) ∈ monomialsAtPoint L R₄ := by
      refine ⟨hRR₄ haR, ha0, fun z hz => ?_⟩
      obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hpis : L.uniformizerForm ∈ L.uniformizerIdeal R := Submodule.subset_span rfl
      obtain ⟨hpisR, n, hn⟩ := hapi hpis
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hn
      refine ⟨?_, n, Submodule.mem_span_singleton.2 ⟨s ^ n * ⟨t, hRR₄ t.2⟩, ?_⟩⟩
      · rw [Subalgebra.smul_def]; exact R₄.mul_mem s.2 (hRR₄ hpisR)
      · rw [Subalgebra.smul_def] at ht
        simp only [Subalgebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_pow, smul_eq_mul]
        rw [← ht]; ring
    have hnu : ¬ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R₄ (a : L.FormField) := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.mem_iff_not_isUnitIn_localizationAt hp ⟨a, haR⟩).1 haP
    exact hρa ((hρ.ker a).2 (hcut _ hmono hnu))
  obtain ⟨n, hn⟩ := key
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hn
  have hgen_sub : imageSet ρ (φ R) ⊆ (Submodule.span R' {ρ hg} : Set K') := by
    rintro z ⟨f, hf, rfl⟩
    rw [hgenφ] at hf
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 hf
    have hsξ : (s : L.FormField) ∈ ξ := hRξ s.2
    have e : f = ⟨s, hsξ⟩ * hg := Subtype.ext (by rw [← hs, Subalgebra.smul_def]; rfl)
    refine Submodule.mem_span_singleton.2 ⟨⟨ρ ⟨s, hsξ⟩, hImR _ s.2⟩, ?_⟩
    rw [Subalgebra.smul_def, e, map_mul]
    rfl
  intro w hw
  have hw' : w ∈ Submodule.span R' {ρ hg} := Submodule.span_le.2 hgen_sub hw
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hw'
  refine ⟨?_, n, Submodule.mem_span_singleton.2 ⟨r ^ n * c, ?_⟩⟩
  · rw [Subalgebra.smul_def]; exact R'.mul_mem r.2 (hImR hg hhR)
  · have hc' : (c : K') * ρ a = ρ hg ^ n := by simpa [Subalgebra.smul_def, smul_eq_mul] using hc
    simp only [Subalgebra.smul_def, MulMemClass.coe_mul, SubmonoidClass.coe_pow, mul_pow, smul_eq_mul]
    rw [mul_assoc, hc']

end Desingularization.SemistableReduction.LevelIdeals
