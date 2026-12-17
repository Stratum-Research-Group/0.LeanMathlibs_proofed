import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.ModelBoundsIdeal
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem hasNormalizedTubeNeighborhood_of_idealNorm_le (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (LF : LocalizationProperties vk) {A : LocalizedFrame vk} {J a b s₂ a' b' : IdealSheaf vk A.K}
    (hJ : A.IsStableIdeal J) (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) (ha' : A.IsStableIdeal a') (hb' : A.IsStableIdeal b') (h₂ : A.IsStableIdeal s₂)
    (pe : ∀ R ∈ normalizedBlowup A.variety s₂, IsPrincipalAt (pullback A.variety (idealAdd a' b')) R) {F' : EquivariantVarietyWithBoundary vk A.K A.j} {c' : PresentationChain F' F'.X}
    (hl : IsLocalization A.F F' A.c c' s₂) (pp : BoundaryIdealIsPrincipal F') (hX : F'.X = localizingOpen A s₂ (idealMul J (idealMul a b)) a' b') {X₁ : ℝ}
    (lo : ∀ w ∈ A.F.normalizedTube, A.idealNorm a w ≤ X₁ * A.idealNorm b w → A.idealNorm a' w < A.idealNorm b' w) :
    ∀ w ∈ F'.normalizedTube, idealNorm F'.X (pullback A.variety a) w ≤ X₁ * idealNorm F'.X (pullback A.variety b) w →
      HasNormalizedTubeNeighborhood F' (fun w' => ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety J) w' ∧
        ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety a) w' ∧ ModelBoundsIdealAt F' (fun R => (R : Set A.K)) (pullback A.variety b) w') w := by
  intro w hw hle
  obtain ⟨-, lf2, lf3, -, -, lf6, -⟩ := LF A s₂ F' c' hl
  have st := (C.see.st A).2.2
  rw [lf3] at hw
  rw [((lf6 a ha.1).2.2 w hw.2).1, ((lf6 b hb.1).2.2 w hw.2).1] at hle
  have lt0 := lo w hw.1 hle
  letI := F'.normTopology
  have mod : F'.IsAdmissibleBlowup F'.X := (L.model.self F').1
  have cont : ContinuousOn (fun u => idealNorm F'.X (pullback A.variety b') u - idealNorm F'.X (pullback A.variety a') u) F'.normalizedTube :=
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
  · have : w ∈ (fun u => idealNorm F'.X (pullback A.variety b') u - idealNorm F'.X (pullback A.variety a') u) ⁻¹' Set.Ioi 0 ∩ F'.normalizedTube := by
      refine ⟨?_, lf3 ▸ hw⟩
      simp only [Set.mem_preimage, Set.mem_Ioi, sub_pos]
      rw [((lf6 b' hb'.1).2.2 w hw.2).1, ((lf6 a' ha'.1).2.2 w hw.2).1]
      exact lt0
    rw [hu'] at this
    exact this.1
  · intro w' h'
    obtain ⟨lt', t⟩ := key w' h'
    obtain ⟨R, hR, c⟩ := t.2.2
    have hRV : R ∈ localizingOpen A s₂ (idealMul J (idealMul a b)) a' b' := hX ▸ hR
    have hRn : R ∈ normalizedBlowup A.variety s₂ := by
      rcases hRV with h | h
      exacts [h.1, h.1.1]
    have tA : w' ∈ A.F.tube A.variety := lf2 t
    rcases hRV with h | ⟨⟨-, g⟩, ⟨-, pE⟩⟩
    · exfalso
      have := (C.cn.level h₂.1 ha'.1 hb'.1 hRn (pe R hRn) (mem_tube_singleton_of_hasCenter tA c)).1 h.2
      linarith
    · obtain ⟨pJ, pab⟩ := (C.cn.pr_mul h₂.1 hJ.1 (st _ _ ha hb).1.1 hRn).1 pE
      obtain ⟨pa, pb⟩ := (C.cn.pr_mul h₂.1 ha.1 hb.1 hRn).1 pab
      exact ⟨modelBoundsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hJ.1 pJ, modelBoundsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g ha.1 pa,
        modelBoundsIdealAt_one_of_isPrincipalAt L C LF hl pp t hR c g hb.1 pb⟩

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ModelBoundsIdeal
