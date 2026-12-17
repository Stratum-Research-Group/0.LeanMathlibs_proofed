import Desingularization.SemistableReduction.SeriesFamilies.BallPresentationCharts
import Desingularization.FunctorialResolution.BlockChains.SeriesFamilies.LocallyBallSpaces
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ} {s : Desingularization.LogRegularModels.IdealSheaf k A.K} {V : Desingularization.LogRegularModels.Model k A.K}
  {C : Desingularization.LogRegularModels.TorusInvariantPair k B.K B.j} {c : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain C C.X} {J' : Desingularization.LogRegularModels.IdealSheaf k B.K}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.exists_chart_ballPresentation_of_mem (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsBallLocalization A B i T N s V C c J') (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hCoherentIdealProperties : CoherentIdealProperties k) (hNormBlowupChartDescription : NormalizedBlowupChartDescription k)
    (hLogChartBallPresentationProps : LogChartBallPresentationProperties k) (hSA : CoeffSpanProperties k) (hCF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeProperties k) (hGC : LogCharts.ExistsLogChartNearPoint k) (hBA : CarrierOfBall k)
    (H : ∀ z ∈ C.X, ∀ y ∈ V, Desingularization.LogRegularModels.Dominates z (y.map i) → ∀ p, IsBallPresentation i A.uniformizerIdeal y ![T] T p → PreservesCoeffs p.τ z)
    {z : Subalgebra k B.K} (hz : z ∈ C.X) :
    ∃ (A' : Subalgebra k B.K) (p : LocalPresentation k B.K), z ∈ Desingularization.LogRegularModels.spec A' ∧ Desingularization.LogRegularModels.IsAffineChart A' ∧ Desingularization.LogRegularModels.spec A' ⊆ C.X ∧ p.T = T ∧
      p.IsAlgebraicOn A' ∧ p.IsGroupLaw ∧ (∃ R₁ ∈ V, IsBallPresentation i A.uniformizerIdeal R₁ ![T] T p) ∧ _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.IsLocallyBall i T V A' p := by
  have hv := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPureTranscendentalBasis_of_isOneVariableCube h.cube
  obtain ⟨y, hyV, hdom⟩ := h.ov z hz
  have cy : Desingularization.LogRegularModels.LogCoordinates y (A.uniformizerIdeal y) := (h.good y hyV).some
  obtain ⟨affineChart, hA0, hyA0, hA0V⟩ := h.op.2 y hyV
  obtain ⟨S, hSfin, hSA0, -, hSgen⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isIdealSheaf_uniformizerIdeal h hCoherentIdealProperties affineChart hA0 hA0V
  obtain ⟨s0, hs0, hs0u, a₀, hLC⟩ := hGC A.K A.uniformizerIdeal affineChart y hA0 hyA0 ⟨S, hSfin, hSA0, hSgen⟩ cy
  obtain ⟨-, hspecAy⟩ := hB.away_chart hA0 hs0 hs0u.2.1
  have hAyV : Desingularization.LogRegularModels.spec (away affineChart s0) ⊆ V := by rw [hspecAy]; exact fun R hR => hA0V hR.1
  have hyAy : y ∈ Desingularization.LogRegularModels.spec (away affineChart s0) := by rw [hspecAy]; exact ⟨hyA0, hs0u⟩
  obtain ⟨τ₀, -, hLS⟩ := hLogChartBallPresentationProps.chart A.uniformizerIdeal (away affineChart s0) cy.e cy.Q cy.y cy.W a₀ hLC
  obtain ⟨-, hπy, -⟩ := _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPoint_uniformizerIdeal_le_and_ne_zero h hCoherentIdealProperties hyV
  have hLy := hLS y hyAy hπy
  obtain ⟨p, eb, hball, hε, hgrp⟩ := hLogChartBallPresentationProps.ex i T _ _ τ₀ hv hLy.move hLy.tr hLy.sep
  obtain ⟨Γ, hΓfin, hΓ⟩ := Subalgebra.fg_def.1 hLC.1.1
  obtain ⟨A1, hA1, hzA1, hA1X⟩ := hVar.pt C.var hz
  have hsub : (i '' Γ ∪ {T}) ⊆ z := by
    rintro _ (⟨g, hg, rfl⟩ | hg)
    · have hgA : g ∈ away affineChart s0 := by rw [← hΓ]; exact Algebra.subset_adjoin hg
      exact hdom.1 ((map_mem_map_iff i).2 (le_of_mem_spec hB hyAy hgA))
    · rw [Set.mem_singleton_iff.1 hg]; exact _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.adjoinedVar_mem h hCF hz
  obtain ⟨f, hfA1, hfu, hfsub⟩ := hB.spread hzA1 ((hΓfin.image i).union (Set.finite_singleton T)) hsub
  obtain ⟨hA'c, hspecA'⟩ := hB.away_chart hA1 hfA1 hfu.2.1
  have hA'X : Desingularization.LogRegularModels.spec (away A1 f) ⊆ C.X := by rw [hspecA']; exact fun R hR => hA1X hR.1
  have hle : (away affineChart s0).map i ≤ away A1 f := by
    rw [← hΓ, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    exact fun x hx => hfsub (Or.inl hx)
  have hTA' : T ∈ away A1 f := hfsub (Or.inr rfl)
  have hP : _root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.IsLocallyBall i T V (away A1 f) p := by
    intro R' hR' y' hy' hdom'
    have hy'Ay := mem_spec_of_dominates hB hVar i (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isNormalVariety_normalizedBlowup h hNormBlowupChartDescription) (hAyV.trans h.op.1) (isLocalSubalgebra_of_mem_spec hB hR')
      (hle.trans (le_of_mem_spec hB hR')) (h.op.1 hy') hdom'
    exact ⟨_, inferInstance, _, _, τ₀, eb, hLS y' hy'Ay (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.isPoint_uniformizerIdeal_le_and_ne_zero h hCoherentIdealProperties hy').2.1, hball⟩
  refine ⟨away A1 f, p, ?_, hA'c, hA'X, hball.1, ?_, hgrp, ⟨y, hyV, (hLogChartBallPresentationProps.pres_iff i T A.uniformizerIdeal y p).2 ⟨cy, eb, hball⟩⟩, hP⟩
  · rw [hspecA']; exact ⟨hzA1, hfu⟩
  · exact isAlgebraicOn_of_isEtaleLogChart hBA i hLC hv hball hε hA'c hle hTA' (_root_.Desingularization.FunctorialResolution.BlockChains.BallFamilies.ExistsBallFamily.preservesCoeffs_of_isLocallyBall h hB hCoherentIdealProperties hLogChartBallPresentationProps hSA hCF H hA'X hP)
end Desingularization.SemistableReduction.BallFamilies.ExistsBallFamily
