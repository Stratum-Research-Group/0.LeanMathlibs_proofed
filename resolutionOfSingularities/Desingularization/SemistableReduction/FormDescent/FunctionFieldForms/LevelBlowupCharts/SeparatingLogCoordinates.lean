import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.ExtendedMaximalIdeals.LogCoordinateBoundary
import Desingularization.SemistableReduction.FormDescent.FunctionFieldForms.LevelBlowupCharts.LogCoordsAtVerticalPoint
import Mathlib
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.LogCoordinateDescent
import Desingularization.SemistableReduction.FormDescent.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.NormalizationAtForms.LevelPropertiesDiscrete
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.SeparatingTranscendenceBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingLogCoordinates
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra

theorem logCoordIsSeparatingTranscendenceBasis_of_logChartNearGoodPoint (k : Type u) [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hG : LogChartNearGoodPoint vk) :
    LogCoordIsSeparatingTranscendenceBasis vk := by
  intro K _ _ π R hR C
  obtain ⟨A, hA, hRA⟩ := hR
  obtain ⟨ϖ, hϖ0, hϖ1, hrad⟩ := C.bdry
  have hϖA : algebraMap k K ϖ ∈ A := A.algebraMap_mem (⟨ϖ, hϖ1.le⟩ : vk.integer)
  let π' : IdealSheaf vk K := fun R' => span R' {algebraMap k K ϖ}
  let C' : LogCoordinates R (π' R) := { C with bdry := ⟨ϖ, hϖ0, hϖ1, SeparatingBases.radical_span_singleton R _⟩ }
  obtain ⟨s, -, -, a₁, hL⟩ :=
    hG K π' A R hA hRA ⟨_, Set.finite_singleton _, ⟨Set.singleton_subset_iff.mpr hϖA, fun _ _ => rfl⟩⟩ C'
  obtain ⟨hA2, -, ⟨hPA, hE⟩, -⟩ := hL
  have hsep := SeparatingBases.isSeparable_of_isEtaleInclusion hB hA2 hPA hE _ (SeparatingBases.monoidTermAlgebra_subset_adjoin C.e C.monoid C.y C.W)
  refine ⟨SeparatingBases.algebraicIndependent_of_isSeparable_of_trdeg_eq _ hsep ?_, hsep⟩
  rw [C.dim, Fintype.card_sum, Fintype.card_sum]
  simp [add_assoc]
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingLogCoordinates

namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP

theorem taylorStableIdealEqSpanTerms_of_taylorMapCoeffRestriction (hC : _root_.Desingularization.SemistableReduction.LevelIdeals.ResidueCharP.LogCoordDescends.{u}) (hLev : ExistsFormContainingLogCoordsAtVerticalPoint.{u}) (hCmp : TaylorMapCoeffRestriction.{u})
    (hcoh : IsTrueOnDiscreteSubfieldsOver.{u} fun _ _ vk _ => Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras.IsCoherentAtChartsAndPoints vk) (p : ℕ) [Fact p.Prime] {kk : Type u} [Field kk] [IsAlgClosed kk]
    [CharP kk p] (g : RankOneBase kk) (hBg : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties g.vE) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.TaylorStableIdealEqSpanTerms g.vE := by
  haveI : Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField g.Eb := Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField.of_perfectField g.Eb
  refine taylorStableIdealEqSpanTerms_of_isMonomial g.vE (stableIdealIsMonomialHorizontal_of_specLocalization g.vE hBg) ?_
  intro K _ _ R πR hR C0 hm τ I ⟨h0, hT, hIdealSubset, hsp, hk⟩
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
    obtain ⟨C', hr, hm', hc, hd, he', ht', hy', hW'⟩ := hC p kk g K L R hF hV hP (logCoordPiBoundary C0) he hy hW ht
    have hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.specLocalizationProperties_of_isCoherentAtChartsAndPoints L.E (hcoh kk g _ L.toDiscreteSubfieldOver)
    have hO2 : ValuedFieldAxioms.ValuedFieldFoundations L.valuation :=
      openConditionDiscreteAtLevels kk g L.toDiscreteSubfieldOver (polynomialCoordinatesAtVerticalPrimesOfLevels kk g L.toDiscreteSubfieldOver) (taylorSeparationAtEveryLevel kk g L.toDiscreteSubfieldOver)
    have hΛ := levelResidueFieldInfinite kk g L.toDiscreteSubfieldOver
    have hGC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartNearGoodPoint L.valuation := ValuedFieldAxioms.logChartNearGoodPoint L.valuation hO2 hΛ
    obtain ⟨hex, -⟩ := ValuedFieldAxioms.taylorMapExistsUnique L.valuation hO2 hΛ L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C'
    obtain ⟨τ', h0', hT', -⟩ := hex 1
    have hsep := (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.SeparatingLogCoordinates.logCoordIsSeparatingTranscendenceBasis_of_logChartNearGoodPoint L.E hBL hGC L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C').2
    have hcmp := hCmp kk g K L C0.r C0.c C0.d C'.r C'.c C'.d hr hc hd C0.e C'.e he' C0.y C'.y hy' C0.W C'.W hW' hsep τ τ' h0
      hT.1 hT.2.1 hT.2.2 h0' hT'.1 hT'.2.1 hT'.2.2
    let Is : Set L.FormField := {x | L.incl x ∈ I}
    have hIsR : Is ⊆ (L.restrictSubalgebra R : Set L.FormField) := fun x hx => hIdealSubset hx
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
    have hML := taylorSeparationAtEveryLevel kk g L.toDiscreteSubfieldOver
    have hTaylorMap := hML L.FormField L.uniformizerIdeal (L.restrictSubalgebra R) hpt C' τ' Is h0' hT' hIsR hIsspan hIscoef
    have hfs' : fs ∈ Is := by show L.incl fs ∈ I; rw [hfs]; exact hf
    rw [hTaylorMap] at hfs'
    have key : ∀ x ∈ Submodule.span (L.restrictSubalgebra R) (Is ∩ {m | ∃ q ∈ C'.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e q}),
        L.incl x ∈ Submodule.span R (I ∩ {m | ∃ q ∈ C0.monoid, q.1 ≠ 0 ∧ m = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C0.e q}) := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨hxI, q, hq, hq0, rfl⟩ := hx
        obtain ⟨h1, h2⟩ := inclusion_monomialTerm_and_mem_polytopeMonoid L hr hm' C0.e C'.e he' C0.t C'.t ht' q hq
        refine Submodule.subset_span ⟨hxI, _, h2, fun h => hq0 (Subtype.ext h), h1⟩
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

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
