import Desingularization.SemistableReduction.LocalDominatingModels.CodimensionInduction
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.LocusPoint
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.PointwiseOrderReduction
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
namespace Desingularization.SemistableReduction.Cubes
namespace TaylorNormInduction
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.lower_of_n_eq {A B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {m : ℕ} (h : B.effectiveDim = A.effectiveDim) (hA : A.ExistsIdealSeeingOfLowerCodim m) : B.ExistsIdealSeeingOfLowerCodim m :=
  fun C m' hC => hA C m' (hC.trans h)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.isGoodAtCenter_of_modelBoundsTaylorNorm (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.ModelBoundsTaylorNorm s a w) : IsLogRegularAtCenterOnBlowup A.F s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1) h

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.modelBoundsTaylorNorm_self (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {s a : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.ModelBoundsTaylorNorm s a w) : A.ModelBoundsTaylorNorm s s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.isGoodAtCenter_of_modelBoundsTaylorNorm C hs ha hw h)).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_modelBoundsTaylorNorm_self (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (ν : ℕ)
    (H : ∀ (a I s : Desingularization.LogRegularModels.IdealSheaf k A.K), A.IsStable a → A.IsStable I → A.IsStable s → ∀ w ∈ A.F.link, A.ModelBoundsTaylorNorm s a w →
      maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w → A.ModelBoundsTaylorNorm s I w) : A.PointwiseOrderReduction ν := by
  intro n a b I s₀ s x' x ha hb hI hs₀ hs hxx
  dsimp only
  refine ⟨s₀, s, hs₀, hs, fun w hw => ⟨fun hO => ?_, fun l hO hE => ⟨?_, fun hle => hE (hle.trans hxx.le)⟩⟩⟩
  · have e := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.modelBoundsTaylorNorm_self C hs₀ ha hw.1 hO.1
    exact ⟨H a I s₀ ha hI hs₀ w hw hO.1 hO.2.2, e, fun _ => e⟩
  · have e := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.modelBoundsTaylorNorm_self C (hs l) ha hw.1 hO.1
    exact ⟨H a I (s l) ha hI (hs l) w hw hO.1 hO.2.2, e, fun _ => e⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.at_zero (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) : A.PointwiseOrderReduction 0 := by
  refine _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_modelBoundsTaylorNorm_self C A 0 fun a I s ha hI hs w hw hsa hD => ?_
  have hg := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.isGoodAtCenter_of_modelBoundsTaylorNorm C hs ha hw.1 hsa
  obtain ⟨hiff, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw.1
  have h0 := (hG hg).1
  exact hiff.2 ⟨hg, by rw [← hD, h0]⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_codim_zero (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (hc : A.CodimLE 0) (ν : ℕ) : A.PointwiseOrderReduction ν :=
  _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_modelBoundsTaylorNorm_self C A ν fun a I s ha hI hs w hw hsa _ =>
    Fm.cod0 A hc s I hs hI w hw.1 (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.isGoodAtCenter_of_modelBoundsTaylorNorm C hs ha hw.1 hsa)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_codim_of_lower (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (Fm : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.CubeTorusBallProperties k) (h : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.PointwiseOrderReductionInduction k) :
    ∀ (ν : ℕ) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (m : ℕ), A.CodimLE m → A.ExistsIdealSeeingOfLowerCodim m → A.PointwiseOrderReduction ν := by
  intro ν
  induction ν with
  | zero => exact fun A _ _ _ => _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.at_zero C A
  | succ ν ih =>
    intro A m hc hL
    cases m with
    | zero => exact _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.of_codim_zero C Fm A hc _
    | succ m =>
      exact h A m ν hc hL fun B hB hcB => ih B (m + 1) hcB (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.lower_of_n_eq hB hL)

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.TaylorNormInduction.eventually_log_sub_mem (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {a b : Desingularization.LogRegularModels.IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {U : Set ℝ} (hU : IsOpen U) (hwU : A.logNorm a w - A.logNorm b w ∈ U) :
    ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N, A.logNorm a w' - A.logNorm b w' ∈ U := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  have hca : Continuous (A.idealNorm a) :=
    continuous_iInf_dom (i := (⟨a, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isCoherentIdeal_and_isCosupportedIn ha.1⟩ : {J : Desingularization.LogRegularModels.IdealSheaf k A.K // Desingularization.LogRegularModels.IsCoherentIdeal A.F.X J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hcb : Continuous (A.idealNorm b) :=
    continuous_iInf_dom (i := (⟨b, _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.isCoherentIdeal_and_isCosupportedIn hb.1⟩ : {J : Desingularization.LogRegularModels.IdealSheaf k A.K // Desingularization.LogRegularModels.IsCoherentIdeal A.F.X J ∧ Desingularization.LogRegularModels.IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hc : ContinuousAt (fun w' => A.logNorm a w' - A.logNorm b w') w :=
    (hca.continuousAt.log (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L ha.1 hw).ne').sub (hcb.continuousAt.log (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LogNorm.idealNorm_pos L hb.1 hw).ne')
  obtain ⟨N, hNs, hNo, hwN⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (hU.mem_nhds hwU))
  exact ⟨N, hNo, hwN, fun w' h => hNs h⟩

end TaylorNormInduction
end Desingularization.SemistableReduction.Cubes
