import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.IdealNormSupNorm
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
namespace ExistsCubeModelOfBallRadiusOfCodim
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} {F : EquivariantVarietyWithBoundary vk K j}

theorem exists_isCenterOnModel (C : LogTaylorCalculus vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) :
    ∃ R, IsCenterOnModel F s w R := (C.cn.ex hs hw).exists

theorem isCenterOnModel_unique (C : LogTaylorCalculus vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) {R R' : Subalgebra vk.integer K}
    (h : IsCenterOnModel F s w R) (h' : IsCenterOnModel F s w R') : R = R' := (C.cn.ex hs hw).unique h h'

theorem hasLogCoordinates_of_isCenterOnModel (C : LogTaylorCalculus vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X)
    (hg : HasLogCoordinatesAtCenter F s w) {R : Subalgebra vk.integer K} (h : IsCenterOnModel F s w R) : HasLogCoordinates (pullback F.X F.π) R := by
  obtain ⟨R', h', g⟩ := hg
  rwa [isCenterOnModel_unique C hs hw h h']

theorem isPrincipalAt_pullback_of_mem_normalizedBlowup (L : AlgebraicLemmas vk) {s : IdealSheaf vk K} (hs : F.IsAdmissibleIdeal F.X s) {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup F.X s) :
    IsPrincipalAt (pullback F.X s) R :=
  (L.standing_hypotheses.nv _ _ F F.X s F.var F.inv hs.1 hs.2.1).2.2.1 R hR

theorem exists_dominates_of_mem_normalizedBlowup {X : ModelSpace vk K} {s : IdealSheaf vk K} {R : Subalgebra vk.integer K} (hR : R ∈ normalizedBlowup X s) : ∃ R₀ ∈ X, Dominates R R₀ := by
  obtain ⟨R₀, h₀, -, -, -, -, -, -, hd⟩ := hR
  exact ⟨R₀, h₀, hd⟩

theorem mem_tube_singleton_of_hasCenter {w : SeminormPoint vk K} (hw : w ∈ F.tube F.X) {R : Subalgebra vk.integer K} (hc : w.HasCenter R) : w ∈ F.tube {R} :=
  ⟨hw.1, hw.2.1, R, rfl, hc⟩

theorem mem_tube_and_hasCenter_of_mem_tube_singleton {w : SeminormPoint vk K} {R R₀ : Subalgebra vk.integer K} (hR₀ : R₀ ∈ F.X) (hd : Dominates R R₀)
    (hw : w ∈ F.tube {R}) : w ∈ F.tube F.X ∧ w.HasCenter R := by
  obtain ⟨h1, h2, R', hR', hc⟩ := hw
  rw [Set.mem_singleton_iff] at hR'
  subst hR'
  exact ⟨⟨h1, h2, R₀, hR₀, hasCenter_of_dominates hc hd⟩, hc⟩
end

structure InductionLevelData (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) where
  M₀ : ℕ
  B : LocalizedFrame vk
  i : A.K →ₐ[k] B.K
  ι : Type
  instFintypeIndex : Fintype ι
  v : ι → B.K
  N : ℕ
  cube : @IsCube k _ vk _ A B i ι instFintypeIndex v (fun _ => N)
  lam : B.K
  s : IdealSheaf vk B.K
  s' : IdealSheaf vk B.K
  a : IdealSheaf vk B.K
  b : IdealSheaf vk B.K
  c : IdealSheaf vk B.K
  M : ℕ
  d₁ : ℕ
  d₂ : ℕ
  d₃ : ℕ
  d₄ : ℕ
  lam_eq : ∀ x, v x = lam
  hM₀ : ∀ w ∈ A.F.tube A.variety, A.idealNorm A.F.π w ^ M₀ ≤ A.idealNorm W w
  lam_st : B.IsStableIdeal (principalIdeal lam)
  lam_mono : ∀ R' ∈ B.variety, lam ∈ monomials B.F.π R'
  st_s : B.IsStableIdeal s
  st_s' : B.IsStableIdeal s'
  st_a : B.IsStableIdeal a
  st_b : B.IsStableIdeal b
  st_c : B.IsStableIdeal c
  M_pos : 0 < M
  lref₁ : IsLogRefinement B.F (pullbackIdeal i A.variety t) s
  pr₁ : ∀ w ∈ B.F.tube B.variety, B.BoundsIdealAt (pullbackIdeal i A.variety t) (idealAdd (idealPow B.F.π (M₀ + 1)) (principalIdeal lam)) w →
    IsPrincipalAtCenter B.F s (idealAdd (idealPow B.F.π (M₀ + 1)) (principalIdeal lam)) w
  lref₂ : IsLogRefinement B.F s s'
  spec : ∀ w ∈ B.F.tube B.variety, HasLogCoordinatesAtCenter B.F s w →
    B.idealNorm c w = supNormOnBall B.F s (pullbackIdeal i A.variety W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (idealAdd (principalIdeal lam) B.F.π) w) w *
      (B.idealNorm s w ^ d₁ * B.idealNorm (idealAdd (principalIdeal lam) B.F.π) w ^ d₂) ∧
    B.idealNorm a w = supNormOnBall B.F s (pullbackIdeal i A.variety W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (idealAdd (principalIdeal lam) B.F.π) w) w ^ M *
      (B.idealNorm s w ^ d₃ * B.idealNorm (idealAdd (principalIdeal lam) B.F.π) w ^ d₄) ∧
    ∀ Λ : ℝ, 0 ≤ Λ → Λ ^ M * B.idealNorm b w = B.idealNorm a w → ∀ r, 0 ≤ r → r ≤ 1 →
      (supNormOnBall B.F s (pullbackIdeal i A.variety W) r w ≤ supNormOnBall B.F s (pullbackIdeal i A.variety W) (B.idealNorm (principalIdeal lam) w / B.idealNorm (idealAdd (principalIdeal lam) B.F.π) w) w ↔
        r ≤ Λ)
  rad : IsRadiusFunction B s' {R ∈ normalizedBlowup B.variety s' | ∃ y ∈ normalizedBlowup B.variety s, HasLogCoordinates B.boundaryIdeal y ∧ Dominates R y}
    (idealMul (pullbackIdeal i A.variety W) (idealMul (idealPow s d₁) (idealPow (idealAdd (principalIdeal lam) B.F.π) d₂))) a b c M 0
  B' : LocalizedFrame vk
  i' : B.K →ₐ[k] B'.K
  T : B'.K
  N' : ℕ
  cube' : IsCubeInOneVariable B B' i' T N'
  hN' : ∀ w ∈ B.F.tube B.variety, B.idealNorm B.F.π w ^ N' ≤ B.idealNorm a w
  Cf : EquivariantVarietyWithBoundary vk B'.K B'.j
  c₀ : PresentationChain Cf Cf.X
  c₁ : PresentationChain Cf Cf.X
  round : IsBallFamilyRound B B' i' T N' s' {R ∈ normalizedBlowup B.variety s' | ∃ y ∈ normalizedBlowup B.variety s, HasLogCoordinates B.boundaryIdeal y ∧ Dominates R y}
    (idealMul (pullbackIdeal i A.variety W) (idealMul (idealPow s d₁) (idealPow (idealAdd (principalIdeal lam) B.F.π) d₂))) a b c M 0 Cf c₀ c₁

attribute [instance] InductionLevelData.instFintypeIndex

namespace InductionLevelData
variable {A : LocalizedFrame vk} {t W : IdealSheaf vk A.K} (D : InductionLevelData A t W)
abbrev pulledCenterIdeal : IdealSheaf vk D.B.K := pullbackIdeal D.i A.variety t
abbrev pulledWallIdeal : IdealSheaf vk D.B.K := pullbackIdeal D.i A.variety W
abbrev levelIdeal : IdealSheaf vk D.B.K := idealAdd (idealPow D.B.F.π (D.M₀ + 1)) (principalIdeal D.lam)
abbrev shiftedIdeal : IdealSheaf vk D.B.K := idealAdd (principalIdeal D.lam) D.B.F.π
noncomputable abbrev normRatio (w : D.B.Point) : ℝ := D.B.idealNorm (principalIdeal D.lam) w / D.B.idealNorm D.shiftedIdeal w
abbrev twistedWallIdeal : IdealSheaf vk D.B.K := idealMul D.pulledWallIdeal (idealMul (idealPow D.s D.d₁) (idealPow D.shiftedIdeal D.d₂))
abbrev dominatingModels : ModelSpace vk D.B.K := {R ∈ normalizedBlowup D.B.variety D.s' | ∃ y ∈ normalizedBlowup D.B.variety D.s, HasLogCoordinates D.B.boundaryIdeal y ∧ Dominates R y}
abbrev wallLevelIdeal : IdealSheaf vk D.B.K := idealMul D.pulledWallIdeal D.levelIdeal
abbrev wallLevelIdealMulRefined : IdealSheaf vk D.B.K := idealMul D.wallLevelIdeal D.s'
abbrev roundingIdeal : IdealSheaf vk D.B'.K := wallBlowupIdeal D.B D.B' D.i' D.T D.s' D.a D.b D.c D.M
abbrev roundedWallIdeal : IdealSheaf vk D.B'.K := pullbackIdeal D.i' D.B.variety D.pulledWallIdeal
end InductionLevelData

end ExistsCubeModelOfBallRadiusOfCodim
end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
