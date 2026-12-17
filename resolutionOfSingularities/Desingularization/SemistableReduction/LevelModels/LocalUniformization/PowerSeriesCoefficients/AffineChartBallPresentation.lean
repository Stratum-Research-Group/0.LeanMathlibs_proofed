import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.AlgebraicityOnLogCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf vk A.K} {V : ModelSpace vk A.K}
  {C : EquivariantVarietyWithBoundary vk B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf vk B.K}

theorem exists_affineChart_ballPresentation (h : IsBallLocalization A B i T N s V C c J') (hB : SpecLocalizationProperties vk) (hVar : VarietyProperties vk) (hIdealSheafProperties : IdealSheafProperties vk) (hNormalizedBlowupProperties : NormalizedBlowupProperties vk)
    (hBallPresentationProperties : BallPresentationProperties vk) (hTL : TranslationMapsFieldOfDefinitionToPowerSeries vk) (hSA : CoeffSpanProperties vk) (hCF : CubeProperties vk) (hGC : LogCharts.LogChartNearGoodPoint vk) (hBA : CarrierOfBall vk)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map (i.restrictScalars vk.integer)) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → MapsCoeffsInto p.τ z)
    {z : Subalgebra vk.integer B.K} (hz : z ∈ C.X) :
    ∃ (A' : Subalgebra vk.integer B.K) (p : LocalPresentation vk B.K), z ∈ spec A' ∧ GlobalPrincipalization.IsAffineChart A' ∧ spec A' ⊆ C.X ∧ p.T = T ∧
      p.IsAlgebraicOn A' ∧ p.HasGroupLaw ∧ (∃ R₁ ∈ V, IsBallPresentation i A.boundaryIdeal R₁ ![T] T p) ∧ IsBallAtPoints i T V A' p := by
  have hv := isPureTranscendentalGeneratedBy_of_isCubeInOneVariable h.cube
  obtain ⟨y, hyV, hdom⟩ := h.ov z hz
  have cy : LogCoordinates y (A.boundaryIdeal y) := (h.good y hyV).some
  obtain ⟨affineChart, hA0, hyA0, hA0V⟩ := h.op.2 y hyV
  obtain ⟨S, hSfin, hSA0, -, hSgen⟩ := isCoherentIdealSheaf_boundaryIdeal h hIdealSheafProperties affineChart hA0 hA0V
  obtain ⟨s0, hs0, hs0u, a₀, hLC⟩ := hGC A.K A.boundaryIdeal affineChart y hA0 hyA0 ⟨S, hSfin, hSA0, hSgen⟩ cy
  obtain ⟨-, hspecAy⟩ := hB.away_chart hA0 hs0 hs0u.2.1
  have hAyV : spec (away affineChart s0) ⊆ V := by rw [hspecAy]; exact fun R hR => hA0V hR.1
  have hyAy : y ∈ spec (away affineChart s0) := by rw [hspecAy]; exact ⟨hyA0, hs0u⟩
  obtain ⟨τ₀, -, hLS⟩ := hBallPresentationProperties.chart A.boundaryIdeal (away affineChart s0) cy.e cy.monoid cy.y cy.W a₀ hLC
  obtain ⟨hpty, hπy, -⟩ := isPoint_and_boundaryIdeal_subset_of_mem h hIdealSheafProperties hyV
  have hLy := hLS y hyAy hπy
  obtain ⟨hEK, hEK'⟩ := essFiniteType_of_isPureTranscendentalGeneratedBy i hv hpty
  obtain ⟨p, eb, hball, hε, hgrp⟩ := hBallPresentationProperties.ex i T _ _ τ₀ hv hLy.move hLy.tr hLy.sep
    (hTL _ _ τ₀ hLy.move hLy.tr hLy.sep hEK) hEK hEK'
  obtain ⟨Γ, hΓfin, hΓ⟩ := Subalgebra.fg_def.1 hLC.1.1
  obtain ⟨A1, hA1, hzA1, hA1X⟩ := hVar.pt C.var hz
  have hsub : (i '' Γ ∪ {T}) ⊆ z := by
    rintro _ (⟨g, hg, rfl⟩ | hg)
    · have hgA : g ∈ away affineChart s0 := by rw [← hΓ]; exact Algebra.subset_adjoin hg
      exact hdom.1 ((apply_mem_map_iff i).2 (le_of_mem_spec hB hyAy hgA))
    · rw [Set.mem_singleton_iff.1 hg]; exact T_mem_of_mem_variety h hCF hz
  obtain ⟨f, hfA1, hfu, hfsub⟩ := hB.spread hzA1 ((hΓfin.image i).union (Set.finite_singleton T)) hsub
  obtain ⟨hA'c, hspecA'⟩ := hB.away_chart hA1 hfA1 hfu.2.1
  have hA'X : spec (away A1 f) ⊆ C.X := by rw [hspecA']; exact fun R hR => hA1X hR.1
  have hle : (away affineChart s0).map (i.restrictScalars vk.integer) ≤ away A1 f := by
    rw [← hΓ, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    exact fun x hx => hfsub (Or.inl hx)
  have hTA' : T ∈ away A1 f := hfsub (Or.inr rfl)
  have hP : IsBallAtPoints i T V (away A1 f) p := by
    intro R' hR' y' hy' hdom'
    have hy'Ay := mem_spec_of_dominates_map hB hVar i (isSeparatedVariety_normalizedBlowup h hNormalizedBlowupProperties) (hAyV.trans h.op.1) (isLocalSubalgebra_of_mem_spec hB hR')
      (hle.trans (le_of_mem_spec hB hR')) (h.op.1 hy') hdom'
    exact ⟨_, inferInstance, _, _, τ₀, eb, hLS y' hy'Ay (isPoint_and_boundaryIdeal_subset_of_mem h hIdealSheafProperties hy').2.1, hball⟩
  refine ⟨away A1 f, p, ?_, hA'c, hA'X, hball.1, ?_, hgrp, ⟨y, hyV, (hBallPresentationProperties.pres_iff i T A.boundaryIdeal y p).2 ⟨cy, eb, hball⟩⟩, hP⟩
  · rw [hspecA']; exact ⟨hzA1, hfu⟩
  · exact isAlgebraicOn_of_isLogChart hBA i hLC hv hball hε hA'c hle hTA' (mapsCoeffsInto_of_isBallAtPoints h hB hIdealSheafProperties hBallPresentationProperties hTL hSA hCF H hA'X hP)
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.ExistsBallFamily
