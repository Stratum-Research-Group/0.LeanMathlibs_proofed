import Desingularization.SemistableReduction.LocalDominatingModels.TaylorNormBoundsOnLinks
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.TaylorNormBoundsAtCenters
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.hasNeighborhoodOnLink_modelBoundsTaylorNorm_of_isFrameLocalization (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (LF : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizationProperties k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {J a b s₂ a' b' : Desingularization.LogRegularModels.IdealSheaf k A.K}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (ha' : A.IsStable a') (hb' : A.IsStable b') (h₂ : A.IsStable s₂)
    (pe : ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s₂, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (addIdeal a' b')) R) {F' : Desingularization.LogRegularModels.TorusInvariantPair k A.K A.j} {c' : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain F' F'.X}
    (hl : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsFrameLocalization A.F F' A.c c' s₂) (pp : IsPrincipalUniformizer F') (hX : F'.X = _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b') {X₁ : ℝ}
    (lo : ∀ w ∈ A.F.link, A.idealNorm a w ≤ X₁ * A.idealNorm b w → A.idealNorm a' w < A.idealNorm b' w) :
    ∀ w ∈ F'.link, Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space a) w ≤ X₁ * Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space b) w →
      HasNeighborhoodOnLink F' (fun w' => ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space J) w' ∧
        ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space a) w' ∧ ModelBoundsTaylorNorm F' (fun R => (R : Set A.K)) (Desingularization.LogRegularModels.pullback A.space b) w') w := by
  intro w hw hle
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A s₂ F' c' hl
  have st := (C.see.st A).2.2
  rw [lf3] at hw
  rw [((lf6 a ha.1).2.2 w hw.2).1, ((lf6 b hb.1).2.2 w hw.2).1] at hle
  have lt0 := lo w hw.1 hle
  letI := F'.normTopology
  have mod : F'.IsNormalizedBlowupModel F'.X := (L.model.self F').1
  have cont : ContinuousOn (fun u => Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space b') u - Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space a') u) F'.link :=
    (L.tubeTopology.cont mod (lf6 b' hb'.1).1.1).sub (L.tubeTopology.cont mod (lf6 a' ha'.1).1.1)
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 cont (Set.Ioi 0) isOpen_Ioi
  have key : ∀ w' ∈ u ∩ F'.link, A.idealNorm a' w' < A.idealNorm b' w' ∧ w' ∈ F'.tube F'.X := by
    intro w' h'
    rw [← hu'] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [lf3] at h2
    simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos] at h1
    rw [((lf6 b' hb'.1).2.2 w' h2.2).1, ((lf6 a' ha'.1).2.2 w' h2.2).1] at h1
    exact ⟨h1, h2.2⟩
  refine ⟨u, hu, ?_, ?_⟩
  · have : w ∈ (fun u => Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space b') u - Desingularization.LogRegularModels.idealNorm F'.X (Desingularization.LogRegularModels.pullback A.space a') u) ⁻¹' Set.Ioi 0 ∩ F'.link := by
      refine ⟨?_, lf3 ▸ hw⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rw [((lf6 b' hb'.1).2.2 w hw.2).1, ((lf6 a' ha'.1).2.2 w hw.2).1]
      exact lt0
    rw [hu'] at this
    exact this.1
  · intro w' h'
    obtain ⟨lt', t⟩ := key w' h'
    obtain ⟨R, hR, c⟩ := t.2.2
    have hRV : R ∈ _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b' := hX ▸ hR
    have hRn : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space s₂ := by
      rcases hRV with h | h
      exacts [h.1, h.1.1]
    have tA : w' ∈ A.F.tube A.space := lf2 t
    rcases hRV with h | ⟨⟨-, g⟩, ⟨-, pE⟩⟩
    · exfalso
      have := (C.cn.level h₂.1 ha'.1 hb'.1 hRn (pe R hRn) (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.mem_tube_singleton_of_hasCenter tA c)).1 h.2
      linarith
    · obtain ⟨pJ, pab⟩ := (C.cn.pr_mul h₂.1 hJ.1 (st _ _ ha hb).1.1 hRn).1 pE
      obtain ⟨pa, pb⟩ := (C.cn.pr_mul h₂.1 ha.1 hb.1 hRn).1 pab
      exact ⟨_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_one_of_isPrincipalAt L C LF hl pp t hR c g hJ.1 pJ, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_one_of_isPrincipalAt L C LF hl pp t hR c g ha.1 pa,
        _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ModelTaylorBounds.modelBoundsTaylorNorm_one_of_isPrincipalAt L C LF hl pp t hR c g hb.1 pb⟩

end Desingularization.SemistableReduction.Cubes.ModelTaylorBounds
