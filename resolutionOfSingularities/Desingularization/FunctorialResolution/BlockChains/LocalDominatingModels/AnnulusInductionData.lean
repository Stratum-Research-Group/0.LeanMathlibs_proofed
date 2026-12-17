import Desingularization.SemistableReduction.LocalDominatingModels.AnnulusInductionData
import Desingularization.FunctorialResolution.BlockChains.LocalDominatingModels.IdealNormBallSup
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.exists_isModelCenter (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) :
    ∃ R, IsCenterOnNormalizedBlowup F s w R := (C.cn.ex hs hw).exists

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isModelCenter_unique (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K}
    (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' := (C.cn.ex hs hw).unique h h'

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isLogRegular_of_isGoodAtCenter (C : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X)
    (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', g⟩ := hg
  rwa [_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isModelCenter_unique C hs hw h h']

theorem _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.isPrincipalAt_of_mem_normalizedBlowup (L : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R :=
  (L.resolutionHypotheses_of_logRegularChartProperties.nv _ _ F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R hR

end

structure _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData (A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) where
  M₀ : ℕ
  B : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k
  i : A.K →ₐ[k] B.K
  ι : Type
  instFintypeCubeIndex : Fintype ι
  v : ι → B.K
  N : ℕ
  cube : @_root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsCube k _ A B i ι instFintypeCubeIndex v (fun _ => N)
  lam : B.K
  s : Desingularization.LogRegularModels.IdealSheaf k B.K
  s' : Desingularization.LogRegularModels.IdealSheaf k B.K
  a : Desingularization.LogRegularModels.IdealSheaf k B.K
  b : Desingularization.LogRegularModels.IdealSheaf k B.K
  c : Desingularization.LogRegularModels.IdealSheaf k B.K
  M : ℕ
  d₁ : ℕ
  d₂ : ℕ
  d₃ : ℕ
  d₄ : ℕ
  lam_eq : ∀ x, v x = lam
  hM₀ : ∀ w ∈ A.F.tube A.space, A.idealNorm A.F.π w ^ M₀ ≤ A.idealNorm W w
  lam_st : B.IsStable (principalIdeal lam)
  lam_mono : ∀ R' ∈ B.space, lam ∈ Desingularization.LogRegularModels.monomials B.F.π R'
  st_s : B.IsStable s
  st_s' : B.IsStable s'
  st_a : B.IsStable a
  st_b : B.IsStable b
  st_c : B.IsStable c
  M_pos : 0 < M
  lref₁ : IsLogRefinement B.F (pullAlong i A.space t) s
  pr₁ : ∀ w ∈ B.F.tube B.space, B.ModelBoundsTaylorNorm (pullAlong i A.space t) (addIdeal (powIdeal B.F.π (M₀ + 1)) (principalIdeal lam)) w →
    IsPrincipalAtCenterOnBlowup B.F s (addIdeal (powIdeal B.F.π (M₀ + 1)) (principalIdeal lam)) w
  lref₂ : IsLogRefinement B.F s s'
  spec : ∀ w ∈ B.F.tube B.space, IsLogRegularAtCenterOnBlowup B.F s w →
    B.idealNorm c w = ballSup B.F s (pullAlong i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w *
      (B.idealNorm s w ^ d₁ * B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w ^ d₂) ∧
    B.idealNorm a w = ballSup B.F s (pullAlong i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w ^ M *
      (B.idealNorm s w ^ d₃ * B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w ^ d₄) ∧
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * B.idealNorm b w = B.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
      (ballSup B.F s (pullAlong i A.space W) r w ≤ ballSup B.F s (pullAlong i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w ↔
        r ≤ Λ)
  rad : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRadiusFunction B s' {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
    (mulIdeal (pullAlong i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0
  B' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k
  i' : B.K →ₐ[k] B'.K
  T : B'.K
  N' : ℕ
  cube' : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsOneVariableCube B B' i' T N'
  hN' : ∀ w ∈ B.F.tube B.space, B.idealNorm B.F.π w ^ N' ≤ B.idealNorm a w
  Cf : Desingularization.LogRegularModels.TorusInvariantPair k B'.K B'.j
  c₀ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain Cf Cf.X
  c₁ : _root_.Desingularization.FunctorialResolution.BlockChains.BallPresentations.PresentationChain Cf Cf.X
  round : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.IsRoundConstruction B B' i' T N' s' {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
    (mulIdeal (pullAlong i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0 Cf c₀ c₁

attribute [instance] _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.instFintypeCubeIndex

namespace InductionData
variable {A : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData A t W)
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.pullbackOfT : Desingularization.LogRegularModels.IdealSheaf k D.B.K := pullAlong D.i A.space t
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.pullbackOfW : Desingularization.LogRegularModels.IdealSheaf k D.B.K := pullAlong D.i A.space W
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.uniformizerPowAddCommonValue : Desingularization.LogRegularModels.IdealSheaf k D.B.K := addIdeal (powIdeal D.B.F.π (D.M₀ + 1)) (principalIdeal D.lam)
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.commonValueAddUniformizer : Desingularization.LogRegularModels.IdealSheaf k D.B.K := addIdeal (principalIdeal D.lam) D.B.F.π
noncomputable abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.normRatio (w : D.B.Point) : ℝ := D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.commonValueAddUniformizer w
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.weightedIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.pullbackOfW (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.commonValueAddUniformizer D.d₂))
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.centerSpace : Desingularization.LogRegularModels.Model k D.B.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup D.B.space D.s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup D.B.space D.s, Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.wallLevelIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.pullbackOfW D.uniformizerPowAddCommonValue
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.wallLevelCenterIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.wallLevelIdeal D.s'
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.roundIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B'.K := _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.roundIdeal D.B D.B' D.i' D.T D.s' D.a D.b D.c D.M
abbrev _root_.Desingularization.FunctorialResolution.BlockChains.Cubes.ExistsModelOnAnnulusOfLowerCodim.InductionData.roundPullbackOfW : Desingularization.LogRegularModels.IdealSheaf k D.B'.K := pullAlong D.i' D.B.space D.pullbackOfW
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
