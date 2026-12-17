import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.MonomialDilatationIdeal
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem dilatationIdealMonomial_of_residuePointGood [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation) (hRC : ResidueChartSpec g)
    (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hH : MonomialIdealsCoherentStable g) (hT : ResiduePointGoodOverLogPoint g) : DilatationIdealMonomial g := by
  intro A L 𝔰 G Y ξ φ σ K' _ _ ρ F' c' a xs s d e h _ hρ hres ha hxs hmono R hRY hlg hσφ
  have aB := ChartAxioms.subalgebraSpectrumProperties kk
  have aV := ChartAxioms.normalVarietyProperties kk
  have aI := ChartAxioms.idealSheafAxioms kk
  have aIc := ChartAxioms.integralClosureAxioms kk
  have lB := hBL L.toDiscreteSubfieldOver
  refine isMonomialAt_dilatationIdeal ?_ ?_ e _ ?_
  · refine isMonomialAt_preimageIdeal hBL hRC hLM hLC hT h hρ hres _ hlg (fun R' _ => aIc.span.1) fun R' hR' hb => ?_
    have pp := isPrincipalUniformizer_of_isVerticalRestriction hIL hRC h hρ hres
    have hst := stableBoundaryPowMulIntegralClosure kk ⟨K', A.j, F', c', pp⟩ a s d ha
    have hgood := (hT A L 𝔰 G Y ξ φ K' ρ F' c' h hρ hres R' hR' R hb hlg).1
    have hloc' := Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isLocalSubalgebra_of_mem aB aV F'.var hR'
    have huq : ∀ R₂, LiesOverLevelPoint Y ρ R' R₂ → R₂ = R := fun R₂ h2 =>
      (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).1 R' R₂ R hloc' h2 hb
    have hat := aI.at_pt (Desingularization.SemistableReduction.SingularLocusIdeals.StableIdealsRestrictAndPullBack.isOpenSubspace_self aV F'.var) F'.idl hR'
    have hπsub : F'.π R' ⊆ R' := hat.1
    have hσb : residueIdeal Y ρ σ R' ⊆ F'.π R' := by
      rw [hres.π_eq R' hR', residueIdeal_eq_spanIn_imageSet huq hb σ, residueIdeal_eq_spanIn_imageSet huq hb φ]
      exact Submodule.span_mono (imageSet_mono hσφ)
    have hia := hmono R' hR' hσb
    have hπm : Desingularization.LogRegularModels.IsMonomialIdeal F'.π F'.π R' := by
      obtain ⟨γ, hγ⟩ := pp R' hR'
      refine Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.isMonomialIdeal_of_eq_spanIn hγ ?_
      intro x hx
      rw [Set.mem_singleton_iff.1 hx]
      have hγm : γ ∈ F'.π R' := by rw [hγ]; exact Submodule.subset_span rfl
      refine ⟨hπsub hγm, ?_, fun f hf => ⟨hπsub hf, 1, by rw [pow_one, ← hγ]; exact hf⟩⟩
      rintro rfl
      obtain ⟨-, -, T, -, ⟨f, hfT, hf0⟩, hT'⟩ := hat
      have : f ∈ F'.π R' := by rw [hT']; exact Submodule.subset_span hfT
      rw [hγ] at this
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
      rw [smul_zero] at hc
      exact hf0 hc.symm
    have hm := (Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus.isMonomialIdeal_mul_add_pow hπsub
      ((Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus.isMonomialIdeal_mul_add_pow hπsub hπm hπm).2.2 s)
      ((Desingularization.SemistableReduction.SingularLocusIdeals.PrincipalizationCalculus.isMonomialIdeal_mul_add_pow hπsub hia hia).2.2 d)).1
    exact ((ChartAxioms.monomialIdealProperties kk ⟨K', A.j, F', c', pp⟩).2.2.1 _ hst.1 R' hR' hgood hm).1
  · by_cases hRξ : R ≤ ξ
    · obtain ⟨A', ⟨r, s', m, t, e', z, hA'⟩, hRA', hA'Y⟩ := hlg
      have hA'R : A' ≤ R := (lB.spec_iff.1 hRA').2.1
      obtain ⟨hA'ξ, -, -⟩ := (hRC A L 𝔰 G Y ξ φ K' ρ h hρ).2 A' hA'.1 hA'Y (hA'R.trans hRξ)
      have hξloc : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := by
        obtain ⟨A₀, -, hA₀, -⟩ := h.op.2 ξ h.memY
        exact (lB.spec_iff.1 hA₀).1
      exact isMonomialAt_closureIdeal lB hLM hLC hA' hRA' (lB.spec_iff.2 ⟨hξloc, hA'ξ⟩) hRξ h.str
    · refine isMonomialAt_of_stalk_eq_self ?_
      ext f
      exact ⟨fun hf => hf.1, fun hf => ⟨hf, fun h' => (hRξ h').elim⟩⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact (hH A L 𝔰 G Y ξ φ h x.1 (hxs x hx)).2.2.2.1 R hRY hlg

theorem dilatationIdealMonomial_of_etaleLogChart [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hIL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IdealSheafProperties L.valuation)
    (hRC : ResidueChartSpec g) (hMR : MonomialResidueIsMonomial g) (hLM : LogChartMonomialsUnitTimesTerm.{u}) (hLC : LogChartMonomialContraction.{u}) (hH : MonomialIdealsCoherentStable g) (hResidueChartIsEtaleLogChart : ResidueChartIsEtaleLogChart g) : DilatationIdealMonomial g :=
  dilatationIdealMonomial_of_residuePointGood g hBL hIL hRC hLM hLC hH (residuePointGoodOverLogPoint_of_residueChartIsEtaleLogChart g hBL hIL hRC hMR hLM hResidueChartIsEtaleLogChart)

end Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses
