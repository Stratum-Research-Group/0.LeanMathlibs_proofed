import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslationAdapted
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : IdealSheaf k A.K} {V : BirationalSpace k A.K}
  {C : TorusVarietyWithBoundary k B.K B.j} {c : PresentationChain C C.X} {J' : IdealSheaf k B.K}

theorem exists_affineChart_isBallInLogCoords (h : IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hNormalizedBlowupProperties : NormalizedBlowupProperties k)
    (hBallTranslationProperties : BallTranslationProperties k) (hSA : PowerSeriesMapProperties k) (hCF : CubeProperties k) (hGC : LogCharts.LogChartOnBasicOpen k) (hBA : BallCarrier k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Dominates z (y.map i) → ∀ p, IsBallPresentation i A.boundaryIdeal y ![T] T p → Preserves p.τ z)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) :
    ∃ (A' : Subalgebra k B.K) (p : LocalPresentation k B.K), z ∈ spec A' ∧ GlobalPresentations.IsAffineChart A' ∧ spec A' ⊆ C.X ∧ p.T = T ∧
      p.IsAdaptedToChart A' ∧ p.IsGroupLaw ∧ (∃ R₁ ∈ V, IsBallPresentation i A.boundaryIdeal R₁ ![T] T p) ∧ IsBallInLogCoords i T V A' p := by
  have hv := isAlgIndepGenerators_of_cube h.cube
  obtain ⟨y, hyV, hdom⟩ := h.ov z hz
  have cy : LogCoordinates y (A.boundaryIdeal y) := (h.good y hyV).some
  obtain ⟨affineChart, hA0, hyA0, hA0V⟩ := h.op.2 y hyV
  obtain ⟨S, hSfin, hSA0, -, hSgen⟩ := isCoherentIdeal_boundaryIdeal h hIdealSheafProperties affineChart hA0 hA0V
  obtain ⟨s0, hs0, hs0u, a₀, hLC⟩ := hGC A.K A.boundaryIdeal affineChart y hA0 hyA0 ⟨S, hSfin, hSA0, hSgen⟩ cy
  obtain ⟨-, hspecAy⟩ := hB.away_chart hA0 hs0 hs0u.2.1
  have hAyV : spec (localizationAway affineChart s0) ⊆ V := by
    rw [hspecAy]
    exact fun R hR => hA0V hR.1
  have hyAy : y ∈ spec (localizationAway affineChart s0) := by
    rw [hspecAy]
    exact ⟨hyA0, hs0u⟩
  obtain ⟨τ₀, -, hLS⟩ := hBallTranslationProperties.chart A.boundaryIdeal (localizationAway affineChart s0) cy.e cy.Q cy.y cy.W a₀ hLC
  obtain ⟨-, hπy, -⟩ := isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hyV
  have hLy := hLS y hyAy hπy
  obtain ⟨p, eb, hball, hε, hgrp⟩ := hBallTranslationProperties.ex i T _ _ τ₀ hv hLy.move hLy.tr hLy.sep
  obtain ⟨Γ, hΓfin, hΓ⟩ := Subalgebra.fg_def.1 hLC.1.1
  obtain ⟨A1, hA1, hzA1, hA1X⟩ := hVar.pt C.var hz
  have hsub : (i '' Γ ∪ {T}) ⊆ z := by
    rintro _ (⟨g, hg, rfl⟩ | hg)
    · have hgA : g ∈ localizationAway affineChart s0 := by
        rw [← hΓ]
        exact Algebra.subset_adjoin hg
      exact hdom.1 ((map_mem_map_iff i).2 (le_of_mem_spec hB hyAy hgA))
    · rw [Set.mem_singleton_iff.1 hg]
      exact T_mem_of_mem_space h hCF hz
  obtain ⟨f, hfA1, hfu, hfsub⟩ := hB.spread hzA1 ((hΓfin.image i).union (Set.finite_singleton T)) hsub
  obtain ⟨hA'c, hspecA'⟩ := hB.away_chart hA1 hfA1 hfu.2.1
  have hA'X : spec (localizationAway A1 f) ⊆ C.X := by
    rw [hspecA']
    exact fun R hR => hA1X hR.1
  have hle : (localizationAway affineChart s0).map i ≤ localizationAway A1 f := by
    rw [← hΓ, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    exact fun x hx => hfsub (Or.inl hx)
  have hTA' : T ∈ localizationAway A1 f := hfsub (Or.inr rfl)
  have hP : IsBallInLogCoords i T V (localizationAway A1 f) p := by
    intro R' hR' y' hy' hdom'
    have hy'Ay := mem_spec_of_dominates_map hB hVar i (isNormalSeparatedVariety_normalizedBlowup h hNormalizedBlowupProperties) (hAyV.trans h.op.1) (isLocalSubalgebra_of_mem_spec hB hR')
      (hle.trans (le_of_mem_spec hB hR')) (h.op.1 hy') hdom'
    exact ⟨_, inferInstance, _, _, τ₀, eb, hLS y' hy'Ay (isPoint_and_boundaryIdeal_nontrivial_of_mem h hIdealSheafProperties hy').2.1, hball⟩
  refine ⟨localizationAway A1 f, p, ?_, hA'c, hA'X, hball.1, ?_, hgrp,
    ⟨y, hyV, (hBallTranslationProperties.pres_iff i T A.boundaryIdeal y p).2 ⟨cy, eb, hball⟩⟩, hP⟩
  · rw [hspecA']
    exact ⟨hzA1, hfu⟩
  · exact isAdaptedToChart_of_isBallTranslation hBA i hLC hv hball hε hA'c hle hTA' (preserves_of_isBallInLogCoords h hB hIdealSheafProperties hBallTranslationProperties hSA hCF H hA'X hP)
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsBallFamily
