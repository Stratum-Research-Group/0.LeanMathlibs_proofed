import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFrame
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.InvariantResidueIdeal
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LevelModelConditions
import Mathlib
import Desingularization.SemistableReduction.ResidueCharP.EqualCharacteristic.LevelPropertiesAtEveryLevel
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk]

theorem existsFrame_of_residueChartSpec_of_cutRegular [Desingularization.PerfectBaseField kk] (g : RankOneBase kk) (hRC : ResidueChartSpec g) (hK : LevelModelStrictStability g) (hCR : GoodUnitBoundaryOffLocus g)
    (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hNL : NormalizedBlowupAtEveryLevel g) : ExistsResidueFrame g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ h hρ
  have hBk := Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk
  have hBL' := hBL L.toDiscreteSubfieldOver
  have hVL' := hVL L.toDiscreteSubfieldOver
  obtain ⟨hRC1, hRC2⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  have hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety (levelModel A L 𝔰) := ((hNL L).var h.ok.var h.mod.idl).1
  have hξW : ξ ∈ levelModel A L 𝔰 := h.op.1 h.memY
  have hkξ : PresentationPreserves L A.c.tor (ξ : Set L.FormField) := (hK A L 𝔰 h.ok h.mod).1 ξ hξW A.c.tor (Or.inl rfl)
  have hkm : PresentationPreserves L A.c.tor (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) := by
    intro f hf d
    obtain ⟨c, hc, e⟩ := h.cl ξ h.memY A.c.tor (Or.inl rfl) f ⟨hf.1, fun _ => hf⟩ d
    exact ⟨c, hc.2 le_rfl, e⟩
  obtain ⟨tor', hind⟩ := exists_inducesReducedPresentation hρ A.c.tor A.c.isTor.1 hkξ hkm
  obtain ⟨O, -, hOg, hξO, -⟩ := h.inv ξ h.memY
  have hfr := exists_eq_div_of_mem_iSup_weightSubmodule hρ hind hBL' hOg hξO
  have hIS := invSpace_residueSpace hρ (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizationInvariant kk) hBL' h.inv hRC2 hind hfr
  have hId := isIdeal_residueIdeal_of_one_mem hρ hBk (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.idealSheafAxioms kk) hBL' hVL' hW h.op.1 h.memY h.inv hRC1 hRC2 h.phiI h.unit
  refine ⟨{ X := normalizedResidueSpace Y ρ
            G := imageGrading hind hfr
            π := residueIdeal Y ρ φ
            var := isNormalVariety_normalizedResidueSpace hBk hBL' hVL' hW h.op h.memY hRC1 hRC2
            inv := hIS
            idl := hId
            πinv := isInvariantIdeal_residueIdeal hBk (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.hasTorusPresentations kk) hBL' h.inv hRC1 h.phiI h.phiS hind hfr hIS hId
            reg := hasLogCoordinates_residueIdeal_of_one_mem hρ hBk hBL' h.inv hRC1 h.phiI h.phiP (hCR A L 𝔰 G Y ξ φ K' ρ h hρ) },
    tor', rfl, fun _ _ => rfl, principal_residueIdeal hBk hBL' h.inv hRC1 h.phiI h.phiP, isTorusPresentation_of_induces hind hfr, hind⟩

end Desingularization.SemistableReduction.LevelIdeals.ResidueCharP
