import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.PointwisePrincipalization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.NormalizedTubeSpace
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
namespace PointwisePrincipalization
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem extendsEquivalenceBelowCodim_of_degreeZeroTrdeg_eq {A B : LocalizedFrame vk} {m : ℕ} (h : B.degreeZeroTrdeg = A.degreeZeroTrdeg) (hA : A.ExtendsEquivalenceBelowCodim m) : B.ExtendsEquivalenceBelowCodim m :=
  fun C m' hC => hA C m' (hC.trans h)

theorem hasLogCoordinatesAtCenter_of_boundsIdealAt (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h : A.BoundsIdealAt s a w) : HasLogCoordinatesAtCenter A.F s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1) h

theorem boundsIdealAt_self_of_boundsIdealAt (C : LogTaylorCalculus vk) {A : LocalizedFrame vk} {s a : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (ha : A.IsStableIdeal a) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) (h : A.BoundsIdealAt s a w) : A.BoundsIdealAt s s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 (hasLogCoordinatesAtCenter_of_boundsIdealAt C hs ha hw h)).1

theorem hasPointwisePrincipalizationUpToOrder_of_boundsIdealAt (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) (ν : ℕ)
    (H : ∀ (a I s : IdealSheaf vk A.K), A.IsStableIdeal a → A.IsStableIdeal I → A.IsStableIdeal s → ∀ w ∈ A.F.normalizedTube, A.BoundsIdealAt s a w →
      maxTaylorCoeffNorm A.F s I ν w = supNormOnBall A.F s I 1 w → A.BoundsIdealAt s I w) : A.HasPointwisePrincipalizationUpToOrder ν := by
  intro n a b I s₀ s x' x ha hb hI hs₀ hs hxx
  dsimp only
  refine ⟨s₀, s, hs₀, hs, fun w hw => ⟨fun hO => ?_, fun l hO hE => ⟨?_, fun hle => hE (hle.trans hxx.le)⟩⟩⟩
  · have e := boundsIdealAt_self_of_boundsIdealAt C hs₀ ha hw.1 hO.1
    exact ⟨H a I s₀ ha hI hs₀ w hw hO.1 hO.2.2, e, fun _ => e⟩
  · have e := boundsIdealAt_self_of_boundsIdealAt C (hs l) ha hw.1 hO.1
    exact ⟨H a I (s l) ha hI (hs l) w hw hO.1 hO.2.2, e, fun _ => e⟩

theorem hasPointwisePrincipalizationUpToOrder_zero (C : LogTaylorCalculus vk) (A : LocalizedFrame vk) : A.HasPointwisePrincipalizationUpToOrder 0 := by
  refine hasPointwisePrincipalizationUpToOrder_of_boundsIdealAt C A 0 fun a I s ha hI hs w hw hsa hD => ?_
  have hg := hasLogCoordinatesAtCenter_of_boundsIdealAt C hs ha hw.1 hsa
  obtain ⟨hiff, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw.1
  have h0 := (hG hg).1
  exact hiff.2 ⟨hg, by rw [← hD, h0]⟩

theorem hasPointwisePrincipalizationUpToOrder_of_codimLE_zero (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (A : LocalizedFrame vk) (hc : A.CodimLE 0) (ν : ℕ) : A.HasPointwisePrincipalizationUpToOrder ν :=
  hasPointwisePrincipalizationUpToOrder_of_boundsIdealAt C A ν fun a I s ha hI hs w hw hsa _ =>
    Fm.cod0 A hc s I hs hI w hw.1 (hasLogCoordinatesAtCenter_of_boundsIdealAt C hs ha hw.1 hsa)

theorem hasPointwisePrincipalizationUpToOrder_of_codimLE (C : LogTaylorCalculus vk) (Fm : CubeFamilyProperties vk) (h : HasPointwisePrincipalizationSuccOfLower vk) :
    ∀ (ν : ℕ) (A : LocalizedFrame vk) (m : ℕ), A.CodimLE m → A.ExtendsEquivalenceBelowCodim m → A.HasPointwisePrincipalizationUpToOrder ν := by
  intro ν
  induction ν with
  | zero => exact fun A _ _ _ => hasPointwisePrincipalizationUpToOrder_zero C A
  | succ ν ih =>
    intro A m hc hL
    cases m with
    | zero => exact hasPointwisePrincipalizationUpToOrder_of_codimLE_zero C Fm A hc _
    | succ m =>
      exact h A m ν hc hL fun B hB hcB => ih B (m + 1) hcB (extendsEquivalenceBelowCodim_of_degreeZeroTrdeg_eq hB hL)

theorem exists_isOpen_logNorm_sub_mem (L : AlgebraicLemmas vk) {A : LocalizedFrame vk} {a b : IdealSheaf vk A.K} (ha : A.IsStableIdeal a) (hb : A.IsStableIdeal b) {w : A.Point}
    (hw : w ∈ A.F.tube A.variety) {U : Set ℝ} (hU : IsOpen U) (hwU : A.logNorm a w - A.logNorm b w ∈ U) :
    ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N, A.logNorm a w' - A.logNorm b w' ∈ U := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  have hca : Continuous (A.idealNorm a) :=
    continuous_iInf_dom (i := (⟨a, LogNorm.isCoherentIdealSheaf_and_isCosupportedIn ha.1⟩ : {J : IdealSheaf vk A.K // IsCoherentIdealSheaf A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hcb : Continuous (A.idealNorm b) :=
    continuous_iInf_dom (i := (⟨b, LogNorm.isCoherentIdealSheaf_and_isCosupportedIn hb.1⟩ : {J : IdealSheaf vk A.K // IsCoherentIdealSheaf A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hc : ContinuousAt (fun w' => A.logNorm a w' - A.logNorm b w') w :=
    (hca.continuousAt.log (LogNorm.idealNorm_pos L ha.1 hw).ne').sub (hcb.continuousAt.log (LogNorm.idealNorm_pos L hb.1 hw).ne')
  obtain ⟨N, hNs, hNo, hwN⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (hU.mem_nhds hwU))
  exact ⟨N, hNo, hwN, fun w' h => hNs h⟩

end PointwisePrincipalization
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
