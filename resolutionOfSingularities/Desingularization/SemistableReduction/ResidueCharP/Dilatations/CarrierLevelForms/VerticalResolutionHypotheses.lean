import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialMultipleQuotients
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem isMonomialIdeal_oneIdeal {k K : Type u} [Field k] [Field K] [Algebra k K] (π : Desingularization.LogRegularModels.IdealSheaf k K) {R : Subalgebra k K} (hπ : π R ⊆ R) :
    Desingularization.LogRegularModels.IsMonomialIdeal π Desingularization.SemistableReduction.BirationalAlgebra.oneIdeal R := by
  refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isMonomialIdeal_of_eq_spanIn (S := {1}) ?_ ?_
  · ext x
    constructor
    · intro hx
      exact Submodule.mem_span_singleton.2 ⟨⟨x, hx⟩, mul_one x⟩
    · intro hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
      exact R.mul_mem a.2 R.one_mem
  · rintro _ rfl
    exact ⟨R.one_mem, one_ne_zero, fun f hf => ⟨hπ hf, 1, Submodule.mem_span_singleton.2 ⟨⟨f ^ 1, R.pow_mem (hπ hf) 1⟩, mul_one _⟩⟩⟩

theorem isPrincipalUniformizer_of_isVerticalRestriction [Desingularization.PerfectBaseField kk] (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g) {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K}
    {𝔰 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {G Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} {ξ : Subalgebra L.valuation.integer L.FormField} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}
    {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {F' : Desingularization.LogRegularModels.TorusInvariantPair kk K' A.j} {c' : Desingularization.SemistableReduction.BallPresentations.PresentationChain F' F'.X}
    (h : VerticalSetting A L 𝔰 G Y ξ φ) (hρ : IsResidueMap L ξ ρ) (hres : IsVerticalRestriction A L Y φ ρ F' c') : Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.IsPrincipalUniformizer F' := by
  intro R' hR'
  have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
  obtain ⟨R, hb, -⟩ := hR'r
  have hloc' := Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem (ChartAxioms.subalgebraSpectrumProperties kk) (ChartAxioms.normalVarietyProperties kk) F'.var hR'
  obtain ⟨γ, hγ⟩ := h.phiP R hb.1
  have hγR : γ ∈ R := ((hIL L.toDiscreteSubfieldOver).at_pt ⟨subset_rfl, h.op.2⟩ h.phiI hb.1).1 (by rw [hγ]; exact Submodule.subset_span rfl)
  exact ⟨_, by
    rw [hres.π_eq R' hR']
    exact residueIdeal_eq_spanIn_singleton_of_eq_span (fun R₂ h2 => (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).1 R' R₂ R hloc' h2 hb) hb φ hγR hγ⟩

theorem deltaProdIdealIsMonomial_of_residuePointGood [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation)
    (hKL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation) (hRC : ResidueChartSpec g) (hMR : MonomialResidueIsMonomial g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hTM : TermMemMonomialIdealImpliesFace.{u})
    (hH : MonomialIdealsCoherentStable g) (hT : ResiduePointGoodOverLogPoint g) : DeltaProdIdealIsMonomial g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' c' 𝒬 h hρ hres h𝒬 R' hR' R hb hlg
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have aI := ChartAxioms.idealSheafAxioms kk
  have lB := hBL L.toDiscreteSubfieldOver
  obtain ⟨hgood, -, -⟩ := hT A L 𝔰 G Y ξ φ K' ρ F' c' h hρ hres R' hR' R hb hlg
  obtain ⟨huq, hch⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  have hR'r : R' ∈ normalizedResidueSpace Y ρ := hres.X_eq ▸ hR'
  have hloc' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem aB aV F'.var hR'
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R' := by
    obtain ⟨A₀, hA₀, hm, -⟩ := aV.pt F'.var hR'
    exact ⟨A₀, hA₀, hm⟩
  have hπsub : F'.π R' ⊆ R' := (aI.at_pt (Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isOpenSubspace_self aV F'.var) F'.idl hR').1
  have hlg' := hlg
  obtain ⟨A', ⟨r, s, m, t, e, z, hA'⟩, hRA', hA'Y⟩ := hlg
  have hA'R : A' ≤ R := (lB.spec_iff.1 hRA').2.1
  obtain ⟨hA'ξ, -, -⟩ := hch A' hA'.1 hA'Y (hA'R.trans hb.2.1)
  have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by
    obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 ξ h.memY
    exact (lB.spec_iff.1 hA₀).1
  have hξA' : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A' := lB.spec_iff.2 ⟨hξloc, hA'ξ⟩
  have hMono : ∀ a : ξ, (a : L.FormField) ∈ monomialsAtPoint L R → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (a : L.FormField) → ρ a ∈ Desingularization.LogRegularModels.monomials F'.π R' := by
    intro a ha hU
    have hM := hMR A L 𝔰 G Y ξ φ K' ρ h hρ R' hR'r R hb a ha ((ne_zero_iff_isUnitIn hρ a).2 hU)
    exact ⟨hM.1, hM.2.1, by rw [hres.π_eq R' hR']; exact hM.2.2⟩
  have hone : ∀ x ∈ monomialsAtPoint L ξ, Desingularization.LogRegularModels.IsMonomialIdeal F'.π (deltaInvProdIdeal Y ρ x) R' := by
    intro x hx
    have hx0 : x ≠ 0 := hx.2.1
    obtain ⟨-, -, -, hmono, -⟩ := hH A L 𝔰 G Y ξ φ h x hx
    have hmR : monomialMultipleIdeal L ξ x R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R (monomialMultipleIdeal L ξ x R ∩ monomialsAtPoint L R) := hmono R hb.1 hlg'
    have hdv : ∀ y ∈ monomialMultipleIdeal L ξ x R, y / x ∈ ξ := fun y hy => div_mem_of_mem_monomialMultipleIdeal lB (hKL L.toDiscreteSubfieldOver) ⟨A', hA'.1, hξA'⟩ hx hb.2.1 hy
    let D₀ : Set K' := {z | ∃ y ∈ monomialMultipleIdeal L ξ x R ∩ monomialsAtPoint L R, ∃ hm : y / x ∈ ξ, ρ ⟨y / x, hm⟩ = z}
    have h0 : D₀ ⊆ deltaGenerators Y ρ x R' := by
      rintro _ ⟨y, hy, hm, rfl⟩
      exact ⟨R, hb, y, hy.1, hm, rfl⟩
    have h1 : deltaGenerators Y ρ x R' ⊆ Desingularization.LogRegularModels.spanIn R' D₀ := by
      rintro _ ⟨R₂, hb₂, y, hy, hm, rfl⟩
      obtain rfl : R₂ = R := huq R' R₂ R hloc' hb₂ hb
      rw [hmR] at hy
      exact (exists_div_mem_map_span hb.2.1 hb.2.2.1 (by intro t ht; exact hdv t ht.1) hy).2
    show Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (deltaGenerators Y ρ x R') = Desingularization.LogRegularModels.spanIn R' (Desingularization.SemistableReduction.SingularLocusIdeals.mulInvIdeal R' (deltaGenerators Y ρ x R') ∩ Desingularization.LogRegularModels.monomials F'.π R')
    rw [mulInvIdeal_eq_of_subset_span R' h0 h1]
    by_cases hex : ∃ δ₀ ∈ D₀, δ₀ ≠ 0
    · obtain ⟨_, ⟨y₀, hy₀, hm₀, rfl⟩, hδ₀⟩ := hex
      rw [← mulInvIdeal_image_mul_left R' D₀ (inv_ne_zero hδ₀)]
      refine mulInvIdeal_eq_spanIn_monomials F'.π hPt hπsub hgood ?_
      rintro _ ⟨_, ⟨y, hy, hm, rfl⟩, rfl⟩
      by_cases hz : ρ ⟨y / x, hm⟩ = 0
      · left; show _ * ρ ⟨y / x, hm⟩ = 0; rw [hz, mul_zero]
      · right
        have hU := (ne_zero_iff_isUnitIn hρ _).1 hz
        have hU₀ := (ne_zero_iff_isUnitIn hρ _).1 hδ₀
        have hy0 : y₀ ≠ 0 := hy₀.2.2.1
        have hq : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn ξ (y / y₀) := by
          have : y / y₀ = (y / x) / (y₀ / x) := by field_simp
          rw [this]; exact valuationRing_isUnitIn_div hU hU₀
        obtain ⟨v, μ, μ₀, hv, hμ, hμU, hμ₀, hμ₀U, he⟩ := exists_div_eq_unit_mul_monomial_div lB hLM hLC hTM hA' hRA' hξA' hb.2.1 hy.2 hy₀.2 hq
        refine ⟨ρ ⟨v, hb.2.1 hv.1⟩, ρ ⟨μ, hμU.1⟩, ρ ⟨μ₀, hμ₀U.1⟩, isUnitIn_mono hb.2.2.1 (isUnitIn_imageSubalgebra_of_isUnitIn hb.2.1 hv), hMono ⟨μ, hμU.1⟩ hμ hμU,
          hMono ⟨μ₀, hμ₀U.1⟩ hμ₀ hμ₀U, ?_⟩
        have hμ₀0 : ρ ⟨μ₀, hμ₀U.1⟩ ≠ 0 := (ne_zero_iff_isUnitIn hρ _).2 hμ₀U
        have hrel : ρ ⟨y / x, hm⟩ * ρ ⟨μ₀, hμ₀U.1⟩ = ρ ⟨v, hb.2.1 hv.1⟩ * ρ ⟨μ, hμU.1⟩ * ρ ⟨y₀ / x, hm₀⟩ := by
          rw [← map_mul, ← map_mul, ← map_mul]
          refine congrArg ρ (Subtype.ext ?_)
          show y / x * μ₀ = v * μ * (y₀ / x)
          have hμ₀' : μ₀ ≠ 0 := hμ₀U.2.1
          rw [div_eq_div_iff hy0 hμ₀'] at he
          field_simp
          linear_combination he
        show (ρ ⟨y₀ / x, hm₀⟩)⁻¹ * ρ ⟨y / x, hm⟩ = _
        rw [eq_div_iff hμ₀0, mul_assoc, hrel]
        field_simp
    · push Not at hex
      refine mulInvIdeal_eq_spanIn_monomials F'.π hPt hπsub hgood fun δ hδ => Or.inl (hex δ hδ)
  have pp := isPrincipalUniformizer_of_isVerticalRestriction hIL hRC h hρ hres
  have hMonomialEqUnitMul := (ChartAxioms.monomialIdealProperties kk ⟨K', A.j, F', c', pp⟩).2.2.2.1 R' hR'
  have : ∀ l : List L.FormField, (∀ x ∈ l, x ∈ monomialsAtPoint L ξ) → Desingularization.LogRegularModels.IsMonomialIdeal F'.π (deltaProdIdeal Y ρ l) R' := by
    intro l
    induction l with
    | nil => intro _; exact isMonomialIdeal_oneIdeal F'.π hπsub
    | cons x l ih =>
      intro hl
      exact (hMonomialEqUnitMul _ _ (hone x (hl x (List.mem_cons_self ..))) (ih fun y hy => hl y (List.mem_cons_of_mem _ hy))).1
  exact this 𝒬 h𝒬

theorem verticalResolutionHypotheses_of_residueChartSpec [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation)
    (hKL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.KrullDomainProperty L.valuation) (hRC : ResidueChartSpec g) (hMR : MonomialResidueIsMonomial g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hTM : TermMemMonomialIdealImpliesFace.{u})
    (hH : MonomialIdealsCoherentStable g) (hResidueChartIsEtaleLogChart : ResidueChartIsEtaleLogChart g) : VerticalResolutionHypotheses g :=
  verticalResolutionHypotheses_of_stable_good_monomial g (residueIdealStableOfStrictlyStable_of_residueChartSpec g hBL hIL hRC) (residuePointGoodOverLogPoint_of_residueChartIsEtaleLogChart g hBL hIL hRC hMR hLM hResidueChartIsEtaleLogChart)
    (deltaProdIdealIsMonomial_of_residuePointGood g hBL hIL hKL hRC hMR hLM hLC hTM hH (residuePointGoodOverLogPoint_of_residueChartIsEtaleLogChart g hBL hIL hRC hMR hLM hResidueChartIsEtaleLogChart))

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
