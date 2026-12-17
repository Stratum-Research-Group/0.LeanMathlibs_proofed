import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.ModelControlsUnitIdeal
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem modelControlsIdealAt_near_of_isLocalization (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (LF : LocalizationProperties k) {A : LocalizedFrame k} {J a b s₂ a' b' : IdealSheaf k A.K}
    (hJ : A.IsStable J) (ha : A.IsStable a) (hb : A.IsStable b) (ha' : A.IsStable a') (hb' : A.IsStable b') (h₂ : A.IsStable s₂)
    (pe : ∀ R ∈ normalizedBlowup A.space s₂, IsPrincipalAt (pullback A.space (addIdeal a' b')) R) {F' : TorusVarietyWithBoundary k A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' s₂) (pp : BoundaryIdealPrincipal F') (hX : F'.X = localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b') {X₁ : ℝ}
    (lo : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ X₁ * A.idealNorm b w → A.idealNorm a' w < A.idealNorm b' w) :
    ∀ w ∈ F'.normalizedTube, idealNorm F'.X (pullback A.space a) w ≤ X₁ * idealNorm F'.X (pullback A.space b) w →
      IsEventuallyOnNormalizedTube F' (fun w' => ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space J) w' ∧
        ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space a) w' ∧ ModelControlsIdealAt F' (fun R => (R : Set A.K)) (pullback A.space b) w') w := by
  intro w hw hle
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A s₂ F' c' hl
  have st := (C.see.st A).2.2
  rw [lf3] at hw
  rw [((lf6 a ha.1).2.2 w hw.2).1, ((lf6 b hb.1).2.2 w hw.2).1] at hle
  have lt0 := lo w hw.1 hle
  letI := F'.normTopology
  have mod : F'.IsNormalizedBlowup F'.X := (L.model.self F').1
  have cont : ContinuousOn (fun u => idealNorm F'.X (pullback A.space b') u - idealNorm F'.X (pullback A.space a') u) F'.normalizedTube :=
    (L.tubeTopology.cont mod (lf6 b' hb'.1).1.1).sub (L.tubeTopology.cont mod (lf6 a' ha'.1).1.1)
  obtain ⟨u, hu, hu'⟩ := continuousOn_iff'.1 cont (Set.Ioi 0) isOpen_Ioi
  have key : ∀ w' ∈ u ∩ F'.normalizedTube, A.idealNorm a' w' < A.idealNorm b' w' ∧ w' ∈ F'.tube F'.X := by
    intro w' h'
    rw [← hu'] at h'
    obtain ⟨h1, h2⟩ := h'
    rw [lf3] at h2
    simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos] at h1
    rw [((lf6 b' hb'.1).2.2 w' h2.2).1, ((lf6 a' ha'.1).2.2 w' h2.2).1] at h1
    exact ⟨h1, h2.2⟩
  refine ⟨u, hu, ?_, ?_⟩
  · have : w ∈ (fun u => idealNorm F'.X (pullback A.space b') u - idealNorm F'.X (pullback A.space a') u) ⁻¹' Set.Ioi 0 ∩ F'.normalizedTube := by
      refine ⟨?_, lf3 ▸ hw⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rw [((lf6 b' hb'.1).2.2 w hw.2).1, ((lf6 a' ha'.1).2.2 w hw.2).1]
      exact lt0
    rw [hu'] at this
    exact this.1
  · intro w' h'
    obtain ⟨lt', t⟩ := key w' h'
    obtain ⟨R, hR, c⟩ := t.2.2
    have hRV : R ∈ localizingOpen A s₂ (mulIdeal J (mulIdeal a b)) a' b' := hX ▸ hR
    have hRn : R ∈ normalizedBlowup A.space s₂ := by
      rcases hRV with h | h
      exacts [h.1, h.1.1]
    have tA : w' ∈ A.F.tube A.space := lf2 t
    rcases hRV with h | ⟨⟨-, g⟩, ⟨-, pE⟩⟩
    · exfalso
      have := (C.cn.level h₂.1 ha'.1 hb'.1 hRn (pe R hRn) (mem_tube_singleton tA c)).1 h.2
      linarith
    · obtain ⟨pJ, pab⟩ := (C.cn.pr_mul h₂.1 hJ.1 (st _ _ ha hb).1.1 hRn).1 pE
      obtain ⟨pa, pb⟩ := (C.cn.pr_mul h₂.1 ha.1 hb.1 hRn).1 pab
      exact ⟨modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hJ.1 pJ, modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g ha.1 pa,
        modelControlsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hb.1 pb⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.IdealControl
