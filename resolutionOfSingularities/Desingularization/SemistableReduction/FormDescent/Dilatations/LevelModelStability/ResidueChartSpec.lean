import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResiduePreimage
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.ChartDominationOfFormValuation
import Desingularization.SemistableReduction.SncBlowups.NormalizationOfResidueImage
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.LogChartAxioms
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.CoefficientPreservation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.UnitScalingRadical
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.StandingHypotheses
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.FormDescent.Dilatations.LevelModelStability.FormValuationHypotheses
import Desingularization.SemistableReduction.FormDescent.Dilatations.BlowupIdealForms
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.VertexValuations
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
import Desingularization.SemistableReduction.LevelModels.SpreadingOut.NormalizationFiniteness
import Desingularization.SemistableReduction.LocalUniformizationMixedChar.LocalUniformizationMonomialDenominators
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FormModels
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.IdealFormsOnCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.PresentationFamilies
import Desingularization.SemistableReduction.FormDescent.Toroidalization.RelativeResolutionInduction
import Desingularization.SemistableReduction.FormDescent.Toroidalization.SemistableReductionPropositions
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
variable {kk : Type u} [Field kk] {g : RankOneBase kk}

set_option maxHeartbeats 800000 in
theorem residueChartSpec_of_formValuationHypotheses [Desingularization.PerfectBaseField kk] (hL : ∀ {K : Type u} [Field K] [Algebra g.Eb K] (M : FunctionFieldForm g K), FormValuationHypotheses M) : ResidueChartSpec g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ
  have hBk := ChartAxioms.subalgebraSpectrumProperties kk
  have hNk : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite kk := ChartAxioms.normalizationFinite kk
  have hBL := (hL L).base
  have hVL := (hL L).var
  have hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (levelModel A L 𝔰) := ((hL L).normalized_blowup_charts.var h.ok.var h.mod.idl).1
  have hYW : Y ⊆ levelModel A L 𝔰 := h.op.1
  have hlocY : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := fun R hR => by
    obtain ⟨A₁, -, hRA, -⟩ := hVL.pt hW (hYW hR)
    exact (hBL.spec_iff.1 hRA).1
  have huniq : ∀ R' R₁ R₂, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' → LiesOverLevelPoint Y ρ R' R₁ → LiesOverLevelPoint Y ρ R' R₂ → R₁ = R₂ :=
    fun R' R₁ R₂ hR' h1 h2 =>
      hVL.dom_eq hW (hYW h1.1) (hYW h2.1) (isLocalSubalgebra_residuePreimage hρ hR')
        (dominates_preimage_of_dominates_image hρ h1.2.1 (hlocY _ h1.1) h1.2.2)
        (dominates_preimage_of_dominates_image hρ h2.2.1 (hlocY _ h2.1) h2.2.2)
  refine ⟨huniq, fun O hO hOY hOξ => ?_⟩
  have hξO : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := hVL.chart_mem hW (hOY.trans hYW) (hYW h.memY) hOξ
  have hlocO : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O ξ := (hBL.spec_iff.1 hξO).2
  have hch : Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) :=
    (hNk (fg_residueImage_of_fg hρ hO.1 hOξ) (isFrac_residueImage_of_isLocalization hρ hlocO)).1
  have hbelow : ∀ R', R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) →
      ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, LiesOverLevelPoint Y ρ R' R ∧ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R)) := by
    intro R' hR'
    have hl := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hR'
    have hNR : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O) ≤ R' := hl.2.1
    have hOP : O ≤ residuePreimage hρ R' := fun o ho =>
      ⟨hOξ ho, hNR (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.le_normalization hBk _ (apply_mem_imageSubalgebra ρ ⟨o, hOξ ho⟩ ho))⟩
    obtain ⟨R, ⟨hRO, hdom⟩, -⟩ := hBL.centre (isLocalSubalgebra_residuePreimage hρ hl.1) hOP
    have hRξ : R ≤ ξ := hdom.1.trans (residuePreimage_le hρ R')
    have hRR' : imageSubalgebra ρ R ≤ R' := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨f, hf, rfl⟩
      exact (hdom.1 hf).2
    have hb : LiesOverLevelPoint Y ρ R' R := by
      refine ⟨hOY hRO, hRξ, hRR', fun x hx => ?_⟩
      obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hRξ hx.1
      have hfN : (f : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn R := ⟨hf, fun hu => hx.2 (isUnitIn_imageSubalgebra_apply_of_isUnitIn hρ hRξ f hu)⟩
      exact ⟨hRR' (apply_mem_imageSubalgebra ρ f hf), fun hu => (hdom.2 hfN).2 (isUnitIn_residuePreimage_of_isUnitIn_apply hρ f hu)⟩
    have hnorm : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R' := (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isLocal_isNormal_essFiniteType_of_isPoint ⟨_, hch, hR'⟩).2.1
    have hOR : O ≤ R := fun x hx => by
      obtain ⟨p, -, rfl⟩ := hRO
      exact Algebra.subset_adjoin (Or.inl hx)
    exact ⟨R, hRO, hb, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_of_le_of_le hR' (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.normalization_mono hBk (imageSubalgebra_mono ρ hOR))
      (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.normalization_le_of_isNormal hBk hRR' hnorm)⟩
  refine ⟨hlocO, hch, fun R' => ⟨fun hR' => ?_, ?_⟩⟩
  · obtain ⟨R, hRO, hb, hs⟩ := hbelow R' hR'
    exact ⟨⟨R, hb, hs⟩, R, hRO, hb⟩
  · rintro ⟨⟨R₀, hb₀, hs₀⟩, R, hRO, hb⟩
    have hl := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.mem_spec_iff.1 hs₀
    have e := huniq R' R₀ R hl.1 hb₀ hb
    subst e
    have hOR : O ≤ R₀ := fun x hx => by
      obtain ⟨p, -, rfl⟩ := hRO
      exact Algebra.subset_adjoin (Or.inl hx)
    have hNR : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O) ≤ R' :=
      (Desingularization.SemistableReduction.SingularLocusIdeals.NormalizedClosureProperties.normalization_mono hBk (imageSubalgebra_mono ρ hOR)).trans hl.2.1
    obtain ⟨R'', ⟨hR''N, hd⟩, -⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hl.1 hNR
    obtain ⟨R₁, -, hb₁, hs₁⟩ := hbelow R'' hR''N
    have hb₁' : LiesOverLevelPoint Y ρ R' R₁ := ⟨hb₁.1, hb₁.2.1, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_trans hd hb₁.2.2⟩
    have e := huniq R' R₁ R₀ hl.1 hb₁' hb₀
    subst e
    obtain ⟨_, -, hu⟩ := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.existsUnique_mem_spec_dominates hl.1 hl.2.1
    have e1 := hu R' ⟨hs₀, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.dominates_refl R'⟩
    have e2 := hu R'' ⟨hs₁, hd⟩
    rw [e1, ← e2]
    exact hR''N

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
