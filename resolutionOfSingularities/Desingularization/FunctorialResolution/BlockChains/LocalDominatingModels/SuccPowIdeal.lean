import Desingularization.SemistableReduction.LocalDominatingModels.SuccPowIdeal
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.GammaRadiusBallSup
open scoped BigOperators
namespace Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.exists_gaussPoint_ball (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {s : Desingularization.LogRegularModels.IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hg : IsLogRegularAtCenterOnBlowup A.F s w) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    ∃ η ∈ A.F.tube A.space, IsLogRegularAtCenterOnBlowup A.F s η ∧ A.idealNorm s η = A.idealNorm s w ∧ ∀ J, A.F.IsAdmissibleIdeal A.space J →
      A.idealNorm J η = ballSup A.F s J r w ∧ ∀ r', 0 ≤ r' → r' ≤ 1 → ballSup A.F s J r' η = ballSup A.F s J (max r r') w := by
  obtain ⟨R, hR, hgood⟩ := hg
  obtain ⟨η, hη, R', hCn', -, hgood', -, -, hJ⟩ := C.ballPt _ _ _ s A.pp hs w hw R hR hgood r h0 h1
  refine ⟨η, hη, ⟨R', hCn', hgood'⟩, ?_, hJ⟩
  show Desingularization.LogRegularModels.idealNorm A.F.X s η = Desingularization.LogRegularModels.idealNorm A.F.X s w
  rw [(hJ s hs).1]
  obtain ⟨-, -, -, -, -, hBs0, -, hBmono, -⟩ := (C.num _ _ _ s s hs hs w hw).2 ⟨R, hR, hgood⟩
  have hsee : A.ModelBoundsTaylorNorm s s w := ((C.see.ops A s s s hs hs hs w hw).2.2.2.2.2 ⟨R, hR, hgood⟩).1
  have hle := ((C.num _ _ _ s s hs hs w hw).1.1 hsee).2
  refine le_antisymm (le_trans (hBmono r 1 h0 h1 le_rfl) hle) ?_
  rw [← hBs0]; exact hBmono 0 r le_rfl h0 h1

section
variable {K : Type u} [Field K] [Algebra k K]
end

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_succPowIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {c : Desingularization.LogRegularModels.IdealSheaf k A.K} (hc : A.IsStable c) : ∀ m, A.IsStable (succPowIdeal c m)
  | 0 => hc
  | m + 1 => ((C.see.st A).2.2 _ _ (isStable_succPowIdeal C A hc m) hc).1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_partialSumIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {T : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K} (hT : ∀ n, A.IsStable (T n)) : ∀ m, A.IsStable (partialSumIdeal T m)
  | 0 => hT 0
  | m + 1 => ((C.see.st A).2.2 _ _ (isStable_partialSumIdeal C A hT m) (hT (m + 1))).2.1

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.idealNorm_succPowIdeal (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {c : Desingularization.LogRegularModels.IdealSheaf k A.K} (hc : A.IsStable c) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : ∀ m, A.idealNorm (succPowIdeal c m) w = A.idealNorm c w ^ (m + 1)
  | 0 => by simp [succPowIdeal]
  | m + 1 => by
    have ih := idealNorm_succPowIdeal L C A hc hw m
    simp only [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame.idealNorm] at ih ⊢
    show Desingularization.LogRegularModels.idealNorm A.F.X (mulIdeal (succPowIdeal c m) c) w = _
    rw [(L.valuation_point.norm_ops A.F.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_succPowIdeal C A hc m).1.1 hc.1.1 hw.2.2).1, ih, ← pow_succ]

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.idealNorm_partialSumIdeal_isGreatest (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {T : ℕ → Desingularization.LogRegularModels.IdealSheaf k A.K} (hT : ∀ n, A.IsStable (T n)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : ∀ m, (∀ n ≤ m, A.idealNorm (T n) w ≤ A.idealNorm (partialSumIdeal T m) w) ∧
      ∃ n ≤ m, A.idealNorm (partialSumIdeal T m) w = A.idealNorm (T n) w
  | 0 => ⟨fun n hn => by rw [Nat.le_zero.1 hn]; rfl, ⟨0, le_rfl, rfl⟩⟩
  | m + 1 => by
    have e : A.idealNorm (partialSumIdeal T (m + 1)) w = max (A.idealNorm (partialSumIdeal T m) w) (A.idealNorm (T (m + 1)) w) :=
      (L.valuation_point.norm_ops A.F.var (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_partialSumIdeal C A hT m).1.1 (hT (m + 1)).1.1 hw.2.2).2.1
    obtain ⟨ih1, n, hn, ih2⟩ := idealNorm_partialSumIdeal_isGreatest L C A hT hw m
    rw [e]
    refine ⟨fun n' hn' => ?_, ?_⟩
    · rcases Nat.lt_or_ge n' (m + 1) with h | h
      · exact le_trans (ih1 n' (Nat.lt_succ_iff.1 h)) (le_max_left _ _)
      · rw [le_antisymm hn' h]; exact le_max_right _ _
    · rcases le_total (A.idealNorm (partialSumIdeal T m) w) (A.idealNorm (T (m + 1)) w) with h | h
      · exact ⟨m + 1, le_rfl, max_eq_right h⟩
      · exact ⟨n, Nat.le_succ_of_le hn, (max_eq_left h).trans ih2⟩

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isPrincipalAt_pullback_succPowIdeal (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) {t c : Desingularization.LogRegularModels.IdealSheaf k A.K} (ht : A.F.IsAdmissibleIdeal A.space t) (hc : A.IsStable c) {R : Subalgebra k A.K}
    (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup A.space t) (hp : IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space c) R) : ∀ m, IsPrincipalAt (Desingularization.LogRegularModels.pullback A.space (succPowIdeal c m)) R
  | 0 => hp
  | m + 1 => (C.cn.pr_mul ht (_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsGammaRadius.isStable_succPowIdeal C A hc m).1 hc.1 hR).2 ⟨isPrincipalAt_pullback_succPowIdeal C A ht hc hR hp m, hp⟩

end Desingularization.SemistableReduction.Cubes.ExistsGammaRadius
