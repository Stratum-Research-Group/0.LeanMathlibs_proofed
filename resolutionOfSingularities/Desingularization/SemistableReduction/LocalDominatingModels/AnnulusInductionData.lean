import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LocalDominatingModels.IdealNormBallSup
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.Cubes
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses
universe u
namespace ExistsModelOnAnnulusOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : Desingularization.LogRegularModels.TorusInvariantPair k K j}

theorem exists_isModelCenter (C : NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) :
    ∃ R, IsCenterOnNormalizedBlowup F s w R := (C.cn.ex hs hw).exists

theorem isModelCenter_unique (C : NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K}
    (h : IsCenterOnNormalizedBlowup F s w R) (h' : IsCenterOnNormalizedBlowup F s w R') : R = R' := (C.cn.ex hs hw).unique h h'

theorem isLogRegular_of_isGoodAtCenter (C : NormCalculus k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X)
    (hg : IsLogRegularAtCenterOnBlowup F s w) {R : Subalgebra k K} (h : IsCenterOnNormalizedBlowup F s w R) : Desingularization.LogRegularModels.IsLogRegular (Desingularization.LogRegularModels.pullback F.X F.π) R := by
  obtain ⟨R', h', g⟩ := hg
  rwa [isModelCenter_unique C hs hw h h']

theorem isPrincipalAt_of_mem_normalizedBlowup (L : LocalAlgebraInputs k) {s : Desingularization.LogRegularModels.IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X s) :
    IsPrincipalAt (Desingularization.LogRegularModels.pullback F.X s) R :=
  (L.resolutionHypotheses_of_logRegularChartProperties.nv _ _ F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R hR

theorem exists_dominates_of_mem_normalizedBlowup {X : Desingularization.LogRegularModels.Model k K} {s : Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.normalizedBlowup X s) : ∃ R₀ ∈ X, Desingularization.LogRegularModels.Dominates R R₀ := by
  obtain ⟨R₀, h₀, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R₀, h₀, hd⟩

theorem mem_tube_singleton_of_hasCenter {w : Desingularization.LogRegularModels.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hc : w.HasCenter R) : w ∈ F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, hc⟩

theorem mem_tube_and_hasCenter_of_mem_tube_singleton {w : Desingularization.LogRegularModels.SeminormPoint k K} {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F.X) (hd : Desingularization.LogRegularModels.Dominates R R₀)
    (hw : w ∈ F.tube {R}) : w ∈ F.tube F.X ∧ w.HasCenter R := by
  obtain ⟨h1, h2, R', hR', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  exact ⟨⟨h1, h2, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩
end

structure InductionData (A : LocalizedFrame k) (t W : Desingularization.LogRegularModels.IdealSheaf k A.K) where
  M₀ : ℕ
  B : LocalizedFrame k
  i : A.K →ₐ[k] B.K
  ι : Type
  instFintypeCubeIndex : Fintype ι
  v : ι → B.K
  N : ℕ
  cube : @IsCube k _ A B i ι instFintypeCubeIndex v (fun _ => N)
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
  rad : IsRadiusFunction B s' {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
    (mulIdeal (pullAlong i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0
  B' : LocalizedFrame k
  i' : B.K →ₐ[k] B'.K
  T : B'.K
  N' : ℕ
  cube' : IsOneVariableCube B B' i' T N'
  hN' : ∀ w ∈ B.F.tube B.space, B.idealNorm B.F.π w ^ N' ≤ B.idealNorm a w
  Cf : Desingularization.LogRegularModels.TorusInvariantPair k B'.K B'.j
  c₀ : PresentationChain Cf Cf.X
  c₁ : PresentationChain Cf Cf.X
  round : IsRoundConstruction B B' i' T N' s' {R ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup B.space s, Desingularization.LogRegularModels.IsLogRegular B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
    (mulIdeal (pullAlong i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0 Cf c₀ c₁

attribute [instance] InductionData.instFintypeCubeIndex

namespace InductionData
variable {A : LocalizedFrame k} {t W : Desingularization.LogRegularModels.IdealSheaf k A.K} (D : InductionData A t W)
abbrev pullbackOfT : Desingularization.LogRegularModels.IdealSheaf k D.B.K := pullAlong D.i A.space t
abbrev pullbackOfW : Desingularization.LogRegularModels.IdealSheaf k D.B.K := pullAlong D.i A.space W
abbrev uniformizerPowAddCommonValue : Desingularization.LogRegularModels.IdealSheaf k D.B.K := addIdeal (powIdeal D.B.F.π (D.M₀ + 1)) (principalIdeal D.lam)
abbrev commonValueAddUniformizer : Desingularization.LogRegularModels.IdealSheaf k D.B.K := addIdeal (principalIdeal D.lam) D.B.F.π
noncomputable abbrev normRatio (w : D.B.Point) : ℝ := D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.commonValueAddUniformizer w
abbrev weightedIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.pullbackOfW (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.commonValueAddUniformizer D.d₂))
abbrev centerSpace : Desingularization.LogRegularModels.Model k D.B.K := {R ∈ Desingularization.LogRegularModels.normalizedBlowup D.B.space D.s' | ∃ y ∈ Desingularization.LogRegularModels.normalizedBlowup D.B.space D.s, Desingularization.LogRegularModels.IsLogRegular D.B.uniformizerIdeal y ∧ Desingularization.LogRegularModels.Dominates R y}
abbrev wallLevelIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.pullbackOfW D.uniformizerPowAddCommonValue
abbrev wallLevelCenterIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B.K := mulIdeal D.wallLevelIdeal D.s'
abbrev roundIdeal : Desingularization.LogRegularModels.IdealSheaf k D.B'.K := Desingularization.SemistableReduction.Cubes.roundIdeal D.B D.B' D.i' D.T D.s' D.a D.b D.c D.M
abbrev roundPullbackOfW : Desingularization.LogRegularModels.IdealSheaf k D.B'.K := pullAlong D.i' D.B.space D.pullbackOfW
end InductionData

end ExistsModelOnAnnulusOfLowerCodim
end Desingularization.SemistableReduction.Cubes
