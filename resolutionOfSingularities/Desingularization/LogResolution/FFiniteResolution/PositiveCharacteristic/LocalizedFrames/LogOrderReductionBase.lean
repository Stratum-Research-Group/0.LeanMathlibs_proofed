import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
namespace PointwiseLogOrderReduction
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem lower_of_dim_eq {A B : LocalizedFrame k} {m : ℕ} (h : B.effectiveDim = A.effectiveDim) (hA : A.ResolvedInLowerCodim m) : B.ResolvedInLowerCodim m :=
  fun C m' hC => hA C m' (hC.trans h)

theorem isLogRegularAtCenter_of_isDominatedAt (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : IsLogRegularAtCenter A.F s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1) h

theorem isDominatedAt_self (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : A.IsDominatedAt s s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 (isLogRegularAtCenter_of_isDominatedAt C hs ha hw h)).1

theorem pointwiseLogOrderReductionAt_of_isDominatedAt_self (C : OrderCalculus k) (A : LocalizedFrame k) (ν : ℕ)
    (H : ∀ (a I s : IdealSheaf k A.K), A.IsStable a → A.IsStable I → A.IsStable s → ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt s a w →
      maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w → A.IsDominatedAt s I w) : A.PointwiseLogOrderReduction ν := by
  intro n a b I s₀ s x' x ha hb hI hs₀ hs hxx
  dsimp only
  refine ⟨s₀, s, hs₀, hs, fun w hw => ⟨fun hO => ?_, fun l hO hE => ⟨?_, fun hle => hE (hle.trans hxx.le)⟩⟩⟩
  · have e := isDominatedAt_self C hs₀ ha hw.1 hO.1
    exact ⟨H a I s₀ ha hI hs₀ w hw hO.1 hO.2.2, e, fun _ => e⟩
  · have e := isDominatedAt_self C (hs l) ha hw.1 hO.1
    exact ⟨H a I (s l) ha hI (hs l) w hw hO.1 hO.2.2, e, fun _ => e⟩

theorem pointwiseLogOrderReductionAt_zero (C : OrderCalculus k) (A : LocalizedFrame k) : A.PointwiseLogOrderReduction 0 := by
  refine pointwiseLogOrderReductionAt_of_isDominatedAt_self C A 0 fun a I s ha hI hs w hw hsa hD => ?_
  have hg := isLogRegularAtCenter_of_isDominatedAt C hs ha hw.1 hsa
  obtain ⟨hiff, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw.1
  have h0 := (hG hg).1
  exact hiff.2 ⟨hg, by rw [← hD, h0]⟩

theorem pointwiseLogOrderReductionAt_of_codim_zero (C : OrderCalculus k) (Fm : FamilyProperties k) (A : LocalizedFrame k) (hc : A.HasCodimLE 0) (ν : ℕ) : A.PointwiseLogOrderReduction ν :=
  pointwiseLogOrderReductionAt_of_isDominatedAt_self C A ν fun a I s ha hI hs w hw hsa _ =>
    Fm.cod0 A hc s I hs hI w hw.1 (isLogRegularAtCenter_of_isDominatedAt C hs ha hw.1 hsa)

theorem pointwiseLogOrderReductionAt_of_lower (C : OrderCalculus k) (Fm : FamilyProperties k) (h : PointwiseLogOrderReductionSucc k) :
    ∀ (ν : ℕ) (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → A.ResolvedInLowerCodim m → A.PointwiseLogOrderReduction ν := by
  intro ν
  induction ν with
  | zero => exact fun A _ _ _ => pointwiseLogOrderReductionAt_zero C A
  | succ ν ih =>
    intro A m hc hL
    cases m with
    | zero => exact pointwiseLogOrderReductionAt_of_codim_zero C Fm A hc _
    | succ m =>
      exact h A m ν hc hL fun B hB hcB => ih B (m + 1) hcB (lower_of_dim_eq hB hL)

theorem exists_isOpen_nhds_sub_mem (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {U : Set ℝ} (hU : IsOpen U) (hwU : A.logIdealNorm a w - A.logIdealNorm b w ∈ U) :
    ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N, A.logIdealNorm a w' - A.logIdealNorm b w' ∈ U := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  have hca : Continuous (A.idealNorm a) :=
    continuous_iInf_dom (i := (⟨a, TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal ha.1⟩ : {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hcb : Continuous (A.idealNorm b) :=
    continuous_iInf_dom (i := (⟨b, TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal hb.1⟩ : {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hc : ContinuousAt (fun w' => A.logIdealNorm a w' - A.logIdealNorm b w') w :=
    (hca.continuousAt.log (TubeGluing.idealNorm_pos L ha.1 hw).ne').sub (hcb.continuousAt.log (TubeGluing.idealNorm_pos L hb.1 hw).ne')
  obtain ⟨N, hNs, hNo, hwN⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (hU.mem_nhds hwU))
  exact ⟨N, hNo, hwN, fun w' h => hNs h⟩

end PointwiseLogOrderReduction
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
