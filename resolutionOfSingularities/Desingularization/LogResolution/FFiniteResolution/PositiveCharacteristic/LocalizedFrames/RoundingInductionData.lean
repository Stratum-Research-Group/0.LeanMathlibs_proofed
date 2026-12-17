import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.IdealNormBallSupBound
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
namespace SliceConditionOfLowerCodim
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : TorusVarietyWithBoundary k K j}

theorem exists_isCenterOnModel (C : OrderCalculus k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) :
    ∃ R, IsCenterOnBlowup F s w R := (C.cn.ex hs hw).exists

theorem isCenterOnModel_unique (C : OrderCalculus k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {R R' : Subalgebra k K}
    (h : IsCenterOnBlowup F s w R) (h' : IsCenterOnBlowup F s w R') : R = R' := (C.cn.ex hs hw).unique h h'

theorem isLogRegular_of_isCenterOnModel (C : OrderCalculus k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint k K} (hw : w ∈ F.tube F.X)
    (hg : IsLogRegularAtCenter F s w) {R : Subalgebra k K} (h : IsCenterOnBlowup F s w R) : IsLogRegular (pullback F.X F.π) R := by
  obtain ⟨R', h', g⟩ := hg
  rwa [isCenterOnModel_unique C hs hw h h']

theorem isPrincipalAt_of_mem_normalizedBlowup (L : CommutativeAlgebraHypotheses k) {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) :
    IsPrincipalAt (pullback F.X s) R :=
  (L.localResolutionHypotheses.nv _ _ F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R hR

theorem exists_dominates_of_mem_normalizedBlowup {X : BirationalSpace k K} {s : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup X s) : ∃ R₀ ∈ X, Dominates R R₀ := by
  obtain ⟨R₀, h₀, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R₀, h₀, hd⟩

theorem mem_tube_singleton_of_hasCenter {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hc : w.HasCenterOn R) : w ∈ F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, hc⟩

theorem mem_tube_and_hasCenter_of_mem_tube_singleton {w : SeminormPoint k K} {R R₀ : Subalgebra k K} (hR₀ : R₀ ∈ F.X) (hd : Dominates R R₀)
    (hw : w ∈ F.tube {R}) : w ∈ F.tube F.X ∧ w.HasCenterOn R := by
  obtain ⟨h1, h2, R', hR', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  exact ⟨⟨h1, h2, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩

end

structure InductionStepData (A : LocalizedFrame k) (t W : IdealSheaf k A.K) where
  M₀ : ℕ
  B : LocalizedFrame k
  i : A.K →ₐ[k] B.K
  ι : Type
  instFintypeCubeIndex : Fintype ι
  v : ι → B.K
  N : ℕ
  cube : @IsCube k _ A B i ι instFintypeCubeIndex v (fun _ => N)
  lam : B.K
  s : IdealSheaf k B.K
  s' : IdealSheaf k B.K
  a : IdealSheaf k B.K
  b : IdealSheaf k B.K
  c : IdealSheaf k B.K
  M : ℕ
  d₁ : ℕ
  d₂ : ℕ
  d₃ : ℕ
  d₄ : ℕ
  lam_eq : ∀ x, v x = lam
  hM₀ : ∀ w ∈ A.F.tube A.space, A.idealNorm A.F.π w ^ M₀ ≤ A.idealNorm W w
  lam_st : B.IsStable (principalIdeal lam)
  lam_mono : ∀ R' ∈ B.space, lam ∈ monomials B.F.π R'
  st_s : B.IsStable s
  st_s' : B.IsStable s'
  st_a : B.IsStable a
  st_b : B.IsStable b
  st_c : B.IsStable c
  M_pos : 0 < M
  lref₁ : IsLogRefinement B.F (pullbackIdeal i A.space t) s
  pr₁ : ∀ w ∈ B.F.tube B.space, B.IsDominatedAt (pullbackIdeal i A.space t) (addIdeal (powIdeal B.F.π (M₀ + 1)) (principalIdeal lam)) w →
    IsPrincipalAtCenter B.F s (addIdeal (powIdeal B.F.π (M₀ + 1)) (principalIdeal lam)) w
  lref₂ : IsLogRefinement B.F s s'
  spec : ∀ w ∈ B.F.tube B.space, IsLogRegularAtCenter B.F s w →
    B.idealNorm c w = ballSup B.F s (pullbackIdeal i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w *
      (B.idealNorm s w ^ d₁ * B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w ^ d₂) ∧
    B.idealNorm a w = ballSup B.F s (pullbackIdeal i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w ^ M *
      (B.idealNorm s w ^ d₃ * B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w ^ d₄) ∧
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * B.idealNorm b w = B.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
      (ballSup B.F s (pullbackIdeal i A.space W) r w ≤ ballSup B.F s (pullbackIdeal i A.space W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (addIdeal (principalIdeal lam) B.F.π) w) w ↔
        r ≤ Λ)
  rad : IsRadiusFunction B s' {R ∈ normalizedBlowup B.space s' | ∃ y ∈ normalizedBlowup B.space s, IsLogRegular B.boundaryIdeal y ∧ Dominates R y}
    (mulIdeal (pullbackIdeal i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0
  B' : LocalizedFrame k
  i' : B.K →ₐ[k] B'.K
  T : B'.K
  N' : ℕ
  cube' : IsCubeOneVariable B B' i' T N'
  hN' : ∀ w ∈ B.F.tube B.space, B.idealNorm B.F.π w ^ N' ≤ B.idealNorm a w
  Cf : TorusVarietyWithBoundary k B'.K B'.j
  c₀ : PresentationChain Cf Cf.X
  c₁ : PresentationChain Cf Cf.X
  round : IsBallRound B B' i' T N' s' {R ∈ normalizedBlowup B.space s' | ∃ y ∈ normalizedBlowup B.space s, IsLogRegular B.boundaryIdeal y ∧ Dominates R y}
    (mulIdeal (pullbackIdeal i A.space W) (mulIdeal (powIdeal s d₁) (powIdeal (addIdeal (principalIdeal lam) B.F.π) d₂))) a b c M 0 Cf c₀ c₁

attribute [instance] InductionStepData.instFintypeCubeIndex

namespace InductionStepData
variable {A : LocalizedFrame k} {t W : IdealSheaf k A.K} (D : InductionStepData A t W)
abbrev pullbackTargetIdeal : IdealSheaf k D.B.K := pullbackIdeal D.i A.space t
abbrev pullbackWeightIdeal : IdealSheaf k D.B.K := pullbackIdeal D.i A.space W
abbrev levelIdeal : IdealSheaf k D.B.K := addIdeal (powIdeal D.B.F.π (D.M₀ + 1)) (principalIdeal D.lam)
abbrev coordinateAddBoundaryIdeal : IdealSheaf k D.B.K := addIdeal (principalIdeal D.lam) D.B.F.π
noncomputable abbrev coordinateRatio (w : D.B.Point) : ℝ := D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.coordinateAddBoundaryIdeal w
abbrev twistedPullbackWeightIdeal : IdealSheaf k D.B.K := mulIdeal D.pullbackWeightIdeal (mulIdeal (powIdeal D.s D.d₁) (powIdeal D.coordinateAddBoundaryIdeal D.d₂))
abbrev dominatingSpace : BirationalSpace k D.B.K := {R ∈ normalizedBlowup D.B.space D.s' | ∃ y ∈ normalizedBlowup D.B.space D.s, IsLogRegular D.B.boundaryIdeal y ∧ Dominates R y}
abbrev weightedLevelIdeal : IdealSheaf k D.B.K := mulIdeal D.pullbackWeightIdeal D.levelIdeal
abbrev weightedLevelRefinedIdeal : IdealSheaf k D.B.K := mulIdeal D.weightedLevelIdeal D.s'
abbrev roundedIdeal : IdealSheaf k D.B'.K := roundIdeal D.B D.B' D.i' D.T D.s' D.a D.b D.c D.M
abbrev roundingPullbackWeightIdeal : IdealSheaf k D.B'.K := pullbackIdeal D.i' D.B.space D.pullbackWeightIdeal
end InductionStepData

end SliceConditionOfLowerCodim
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
