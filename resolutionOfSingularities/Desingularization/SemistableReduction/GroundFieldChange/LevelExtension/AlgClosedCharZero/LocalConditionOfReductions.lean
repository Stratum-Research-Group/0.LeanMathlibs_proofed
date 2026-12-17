import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateBoundary
import Desingularization.SemistableReduction.GroundFieldChange.StrataComplex.LogCoordinateLevels
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.TaylorStableIdealsAtAllLevels

open scoped NNReal
open MvPowerSeries
universe u
namespace Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent

theorem localCondition_of_isAlgClosed_of_reductions (hC : LogCoordDescendsToLevel.{u}) (hLev : ExistsLevelContainingLogCoord.{u}) (hCmp : TaylorMapCoeffRestriction.{u})
    (hcoh : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk) {kk : Type u} [Field kk] [IsAlgClosed kk]
    [CharZero kk] (g : RankOneBase kk) [CharZero g.Eb] (hBg : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms g.vE := by
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.of_perfectField g.Eb
  refine taylorStableIdealEqSpanTerms_of_isMonomial g.vE (stableIdealIsMonomialHorizontal_of_specLocalization g.vE hBg) ?_
  intro K _ _ R πR hR C0 hm τ I ⟨h0, hT, hSubsetRing, hsp, hk⟩
  have hV : IsVertical g R := isVertical_of_numVertices_ne_zero C0 hm
  have hF : IsFunctionField g K := by
    obtain ⟨A, hA, -⟩ := hR
    exact isFunctionField_of_fg_of_forall_eq_div A hA.1 hA.2.1
  have hI0 : (0 : K) ∈ I := by rw [← hsp]; exact Submodule.zero_mem _
  have hIadd : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I := fun a ha b hb => by
    rw [← hsp]; exact Submodule.add_mem _ (Submodule.subset_span ha) (Submodule.subset_span hb)
  have hImul : ∀ r ∈ R, ∀ a ∈ I, r * a ∈ I := fun r hr a ha => by
    rw [← hsp]; exact Submodule.smul_mem _ (⟨r, hr⟩ : R) (Submodule.subset_span ha)
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨L, ⟨fs, hfs⟩, hP, hpt, he, hy, hW, ht⟩ := hLev kk g K R πR hR hV C0 f
    obtain ⟨C', hr, hm', hc, hd, he', ht', hy', hW'⟩ := hC kk g K L R hF hV hP (logCoordPiBoundary C0) he hy hW ht
    have hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints L.E (hcoh kk g _ L.toDiscreteSubfieldOver)
    have hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartNearGoodPoint_of_chartEtaleOverLogCoordinates L.E hBL (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.dimensionFormulaFiniteType_of_perfectBaseField (vk := L.valuation) L.E)
      (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.chartEtaleOverLogCoordinates_of_isIntegrallyClosed L.E hBL (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.etaleOfFormallyUnramifiedInjective L.valuation) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.monoidTermAlgebraIsIntegrallyClosed_of_perfectBaseField L.E) Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated)
      Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.polytopeMonoidFinitelyGenerated
    have hCT : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartTaylorExistsUnique L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logChartTaylorExistsUnique_of_specLocalizationProperties L.E hBL
    obtain ⟨hex, -⟩ := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.taylorMapExistsUnique_of_logChartTaylorExistsUnique L.E hBL hGC hCT L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C'
    obtain ⟨τ', h0', hT', -⟩ := hex 1
    have hsep := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.logCoordIsSeparatingTranscendenceBasis_of_perfect L.E hBL hGC L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C').2
    have hcmp := hCmp kk g K L C0.r C0.c C0.d C'.r C'.c C'.d hr hc hd C0.e C'.e he' C0.y C'.y hy' C0.W C'.W hW' hsep τ τ' h0
      hT.1 hT.2.1 hT.2.2 h0' hT'.1 hT'.2.1 hT'.2.2
    let Is : Set L.FormField := {x | L.incl x ∈ I}
    have hIsR : Is ⊆ (L.restrictSubalgebra R : Set L.FormField) := fun x hx => hSubsetRing hx
    have hIsspan : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span (L.restrictSubalgebra R) Is = Is := by
      apply Set.Subset.antisymm
      · intro x hx
        induction hx using Submodule.span_induction with
        | mem x hx => exact hx
        | zero => show L.incl 0 ∈ I; rw [map_zero]; exact hI0
        | add x y _ _ hx hy => show L.incl (x + y) ∈ I; rw [map_add]; exact hIadd _ hx _ hy
        | smul r x _ hx =>
          show L.incl ((r : L.FormField) * x) ∈ I
          rw [map_mul]; exact hImul _ r.2 _ hx
      · exact Submodule.subset_span
    have hIscoef : ∀ x ∈ Is, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.HasCoeffsIn Is (τ' x) := by
      intro x hx N
      show L.incl (coeff N (τ' x)) ∈ I
      rw [hcmp x N]
      exact hk _ hx _
    have hML := taylorStableIdealEqSpanTerms_of_discretelyValuedBaseSubfield L.valuation (isDiscreteBase_discreteSubfieldOver L.toDiscreteSubfieldOver) hBL
    have hmain := hML L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C' τ' Is h0' hT' hIsR hIsspan hIscoef
    have hfs' : fs ∈ Is := by show L.incl fs ∈ I; rw [hfs]; exact hf
    rw [hmain] at hfs'
    have key : ∀ x ∈ Submodule.span (L.restrictSubalgebra R) (Is ∩ {m | ∃ q ∈ C'.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e q}),
        L.incl x ∈ Submodule.span R (I ∩ {m | ∃ q ∈ C0.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C0.e q}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨hxI, q, hq, hq0, rfl⟩ := hx
        obtain ⟨h1, h2⟩ := inclusion_monomialTerm_and_mem_polytopeMonoid L hr hm' C0.e C'.e he' C0.t C'.t ht' q hq
        exact Submodule.subset_span ⟨hxI, _, h2, fun h => hq0 (Subtype.ext h), h1⟩
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul r x _ hx =>
        show L.incl ((r : L.FormField) * x) ∈ _
        rw [map_mul]
        exact Submodule.smul_mem _ (⟨L.incl (r : L.FormField), r.2⟩ : R) hx
    have := key _ hfs'
    rw [← hfs]
    exact this
  · intro f hf
    have : f ∈ (Submodule.span R I : Set K) := Submodule.span_mono Set.inter_subset_left hf
    rwa [show ((Submodule.span R I : Submodule R K) : Set K) = I from hsp] at this

end Desingularization.SemistableReduction.LevelIdeals.GroundFieldDescent
