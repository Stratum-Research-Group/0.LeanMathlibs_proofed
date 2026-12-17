import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.UnitRadiusLogSubmersion
import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ResidueFrame
import Desingularization.SemistableReduction.SeriesFamilies.PresentationsAt
universe u
namespace Desingularization.SemistableReduction.LevelIdeals

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem inducedPresentationsKeepResiduePoint [Desingularization.PerfectBaseField kk] (hRC : ResidueChartSpec g) (hBL : ∀ L : DiscreteSubfield g, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) : InducedPresentationsKeepResiduePoint g := by
  intro A L 𝔰 G Y ξ φ K' _ _ ρ F' tor' m m' h hρ hX hπ hti hm hr R' hR' q' hq' R i hb hle hi
  have hBL' := hBL L.toDiscreteSubfieldOver
  obtain ⟨-, hRC2⟩ := hRC A L 𝔰 G Y ξ φ K' ρ h hρ
  obtain ⟨O, -, hOg, hξO, -⟩ := h.inv ξ h.memY
  have hfr := exists_eq_div_of_mem_iSup_weightSubmodule hρ hti hBL' hOg hξO
  have hIS := invSpace_residueSpace hρ (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalizationInvariant kk) hBL' h.inv hRC2 hti hfr
  refine ⟨(Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.hasTorusPresentations kk).keeps_sp (isTorusPresentation_of_induces hti hfr) hIS R' (hX ▸ hR'), ?_⟩
  exact (Desingularization.SemistableReduction.BallFamilies.PresentationChainWordProperties.preservesCoeffs_of_mem_presentationsAt (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.subalgebraSpectrumProperties kk) (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.normalVarietyProperties kk) (Desingularization.SemistableReduction.LevelIdeals.ChartAxioms.coeffPreservationProperties kk)
    F'.var le_rfl m' hR' hq').1

end Desingularization.SemistableReduction.LevelIdeals
