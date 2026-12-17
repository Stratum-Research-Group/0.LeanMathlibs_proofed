import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.VerticalResolutionHypotheses
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.StableSncMonomialIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.CutOutByMinors.MonomialIdeals
import Desingularization.SemistableReduction.SncBlowups.MonomialIdealOperations
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K}

theorem uniformizerIdeal_subset (R : Subalgebra L.valuation.integer L.FormField) : L.uniformizerIdeal R ⊆ R := by
  intro f hf
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hf
  exact R.mul_mem a.2 (uniformizerForm_mem R)

theorem one_mem_monomialsAtPoint (R : Subalgebra L.valuation.integer L.FormField) : (1 : L.FormField) ∈ monomialsAtPoint L R :=
  mem_monomialsAtPoint_iff.2 ⟨R.one_mem, one_ne_zero, 0, by rw [pow_zero]; exact Submodule.subset_span rfl⟩

theorem isMonomialAt_of_stalk_eq_self {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} (hJ : J R = (R : Set L.FormField)) : IsMonomialAt L J R := by
  refine isMonomialAt_of_eq_span (T := {1}) ?_ (by rintro _ rfl; exact one_mem_monomialsAtPoint R)
  rw [hJ]
  ext x
  constructor
  · intro hx
    exact Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, mul_one x⟩
  · intro hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    exact R.mul_mem a.2 R.one_mem

theorem isMonomialAt_dilatationIdeal {J0 I : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {R : Subalgebra L.valuation.integer L.FormField} (h0 : IsMonomialAt L J0 R) (hI : IsMonomialAt L I R) (e : ℕ)
    (hs : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)) (hh : ∀ h ∈ hs, IsMonomialAt L h.1 R) : IsMonomialAt L (dilatationIdeal J0 I e hs) R := by
  have ops := fun {I J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (a : IsMonomialAt L I R) (b : IsMonomialAt L J R) => Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.PrincipalizationRelationProperties.isMonomialIdeal_mul_add_pow (uniformizerIdeal_subset R) a b
  have key : ∀ (Lc : ℕ) (l : List (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField × ℕ)), (∀ h ∈ l, IsMonomialAt L h.1 R) → IsMonomialAt L (dilatationSumIdeal J0 I e Lc l) R := by
    intro Lc l
    induction l with
    | nil =>
      intro _
      exact (ops (ops ((ops h0 h0).2.2 _) hI).1 ((ops h0 h0).2.2 _)).2.1
    | cons h t ih =>
      intro hl
      exact (ops (ops (hl h (List.mem_cons_self ..)) ((ops h0 h0).2.2 _)).1 (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))).2.1
  exact (ops h0 (key _ hs hh)).1
end

theorem isMonomialAt_preimageIdeal [Desingularization.PerfectBaseField kk] (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hRC : ResidueChartSpec g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hT : ResiduePointGoodOverLogPoint g)
    {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField}
    {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j} {c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X}
    (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ) (hres : IsVerticalRestriction A L Y φ ρ F' c') (J' : Desingularization.LogRegularModels.IdealSheaf kk K') {R : Subalgebra L.valuation.integer L.FormField}
    (hlg : IsLogChartPoint L Y R) (hsp : ∀ R' ∈ F'.X, Desingularization.LogRegularModels.spanIn R' (J' R') = J' R')
    (hJ' : ∀ R' ∈ F'.X, LiesOverLevelPoint Y ρ R' R → Desingularization.LogRegularModels.IsMonomialIdeal F'.π J' R') : IsMonomialAt L (preimageIdeal Y ρ J') R := by
  have lB := hBL L.toDiscreteSubfieldOver
  by_cases hex : ∃ R' ∈ normalizedResidueSpace Y ρ, LiesOverLevelPoint Y ρ R' R
  swap
  · refine isMonomialAt_of_stalk_eq_self ?_
    ext f
    exact ⟨fun hf => hf.1, fun hf => ⟨hf, fun _ R' hR' hb => (hex ⟨R', hR', hb⟩).elim⟩⟩
  obtain ⟨R', hR'r, hb⟩ := hex
  have hR' : R' ∈ F'.X := hres.X_eq ▸ hR'r
  obtain ⟨-, honto, hlift⟩ := hT A L 𝔰 G Y ξ φ K' ρ F' c' h hρ hres R' hR' R hb hlg
  have huq : ∀ R'' ∈ normalizedResidueSpace Y ρ, LiesOverLevelPoint Y ρ R'' R → R'' = R' := by
    have him : ∀ R'' ∈ normalizedResidueSpace Y ρ, LiesOverLevelPoint Y ρ R'' R → R'' = imageSubalgebra ρ R := by
      intro R'' hR'' hb''
      refine le_antisymm (fun y hy => ?_) hb''.2.2.1
      obtain ⟨f, hf, rfl⟩ := (hT A L 𝔰 G Y ξ φ K' ρ F' c' h hρ hres R'' (hres.X_eq ▸ hR'') R hb'' hlg).2.1 y hy
      exact mem_imageSubalgebra f hf
    intro R'' hR'' hb''
    rw [him R'' hR'' hb'', him R' hR'r hb]
  have hmem : ∀ f : ξ, (f : L.FormField) ∈ R → ((f : L.FormField) ∈ preimageIdeal Y ρ J' R ↔ ρ f ∈ J' R') := by
    intro f hf
    constructor
    · intro h1; exact h1.2 f.2 R' hR'r hb
    · intro h1
      refine ⟨hf, fun _ R'' hR'' hb'' => ?_⟩
      rw [huq R'' hR'' hb'']; exact h1
  have hsm : ∀ (c y : K'), c ∈ R' → y ∈ J' R' → c * y ∈ J' R' := by
    intro c y hc hy
    rw [← hsp R' hR']
    exact Submodule.smul_mem _ (⟨c, hc⟩ : R') (Submodule.subset_span hy)
  have hzero : (0 : K') ∈ J' R' := by rw [← hsp R' hR']; exact Submodule.zero_mem _
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hRA', hA'Y⟩ := id hlg
  have hA'R : A' ≤ R := (lB.spec_iff.1 hRA').2.1
  obtain ⟨hA'ξ, -, -⟩ := (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).2 A' hA'.1 hA'Y (hA'R.trans hb.2.1)
  have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by
    obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 ξ h.memY
    exact (lB.spec_iff.1 hA₀).1
  have hcl : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R ∩ monomialsAtPoint L R) :=
    isMonomialAt_closureIdeal lB hLM hLC hA' hRA' (lB.spec_iff.2 ⟨hξloc, hA'ξ⟩) hb.2.1 h.str
  have hclJ : Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R ⊆ preimageIdeal Y ρ J' R := by
    intro f hf
    have hfξ : f ∈ ξ := hb.2.1 hf.1
    refine (hmem ⟨f, hfξ⟩ hf.1).2 ?_
    rw [(hρ.ker ⟨f, hfξ⟩).2 (hf.2 hb.2.1)]; exact hzero
  have hl : ∀ y ∈ Submodule.span R' (J' R' ∩ Desingularization.LogRegularModels.monomials F'.π R'),
      ∃ f : ξ, (f : L.FormField) ∈ Submodule.span R (preimageIdeal Y ρ J' R ∩ monomialsAtPoint L R) ∧ ρ f = y := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem μ hμ =>
      obtain ⟨x, hxM, hxU⟩ := hlift μ hμ.2
      obtain ⟨w, hw, hwe⟩ := honto _ hxU.1
      have hx0 : ρ x ≠ 0 := by
        intro h0; rw [h0, div_zero] at hxU; exact hxU.2.1 rfl
      have hxJ : (x : L.FormField) ∈ preimageIdeal Y ρ J' R := by
        refine (hmem x hxM.1).2 ?_
        have : ρ x = (μ / ρ x)⁻¹ * μ := by
          have := hμ.2.2.1
          field_simp
        rw [this]; exact hsm _ _ hxU.2.2 hμ.1
      refine ⟨w * x, Submodule.smul_mem _ (⟨(w : L.FormField), hw⟩ : R) (Submodule.subset_span ⟨hxJ, hxM⟩), ?_⟩
      rw [map_mul, hwe, div_mul_cancel₀ _ hx0]
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero ρ⟩
    | add a b _ _ ha hb' =>
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨f', hf', rfl⟩ := hb'
      exact ⟨f + f', Submodule.add_mem _ hf hf', RingHom.map_add ρ f f'⟩
    | smul c a _ ha =>
      obtain ⟨f, hf, rfl⟩ := ha
      obtain ⟨w, hw, hwe⟩ := honto _ c.2
      exact ⟨w * f, Submodule.smul_mem _ (⟨(w : L.FormField), hw⟩ : R) hf, by rw [map_mul, hwe]; rfl⟩
  have hsubR : ∀ x ∈ Submodule.span R (preimageIdeal Y ρ J' R ∩ monomialsAtPoint L R), x ∈ R := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact hy.1.1
    | zero => exact R.zero_mem
    | add a b _ _ ha hb' => exact R.add_mem ha hb'
    | smul c a _ ha => exact R.mul_mem c.2 ha
  show preimageIdeal Y ρ J' R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (preimageIdeal Y ρ J' R ∩ monomialsAtPoint L R)
  apply Set.Subset.antisymm
  · intro f hf
    have hfξ : f ∈ ξ := hb.2.1 hf.1
    have h1 := (hmem ⟨f, hfξ⟩ hf.1).1 hf
    rw [hJ' R' hR' hb] at h1
    obtain ⟨f₁, hf₁, he⟩ := hl _ h1
    have h2 : f - f₁ ∈ Desingularization.SemistableReduction.TerminalPresentations.SemistableBlowups.closureIdeal ξ R := by
      refine ⟨R.sub_mem hf.1 (hsubR _ hf₁), fun _ => ?_⟩
      refine (hρ.ker (⟨f, hfξ⟩ - f₁)).1 ?_
      rw [RingHom.map_sub, he, sub_self]
    rw [hcl] at h2
    have h3 : f - f₁ ∈ Submodule.span R (preimageIdeal Y ρ J' R ∩ monomialsAtPoint L R) :=
      Submodule.span_mono (by intro x hx; exact Set.mem_inter (hclJ hx.1) hx.2) h2
    have : f = (f - f₁) + f₁ := by ring
    rw [this]; exact Submodule.add_mem _ h3 hf₁
  · intro f hf
    have hfR := hsubR f hf
    have hfξ : f ∈ ξ := hb.2.1 hfR
    refine (hmem ⟨f, hfξ⟩ hfR).2 ?_
    have := (map_mem_span_imageSet (ρ := ρ) hb.2.1 hb.2.2.1 (by intro x hx; exact hx.1.1) hf).2
    rw [← hsp R' hR']
    refine Submodule.span_mono ?_ this
    rintro _ ⟨x, hx, rfl⟩
    exact (hmem x hx.1.1).1 hx.1

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
