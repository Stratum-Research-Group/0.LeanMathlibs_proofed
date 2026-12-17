import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.SupNormAtGaussPoint
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

def CharacterizationByMonomialBounds : Prop := ∀ (A : LocalizedFrame vk) (t W : IdealSheaf vk A.K) (z : A.Point), A.F.IsAdmissibleIdeal A.variety t → A.F.IsAdmissibleIdeal A.variety W → z ∈ A.F.tube A.variety →
    (A.BallRadiusIsMonomialRoot t W z ↔ ∃ x y, IsCenterOnModel A.F W z x ∧ IsCenterOnModel A.F t z y ∧ HasLogCoordinates A.boundaryIdeal x ∧ HasLogCoordinates A.boundaryIdeal y ∧ Dominates x y ∧
      ∃ m₁ ∈ monomials A.boundaryIdeal x, ∃ m₂ ∈ monomials A.boundaryIdeal x, ∃ N : ℕ, 0 < N ∧ ∀ w ∈ A.F.tube {x}, w.v m₁ ≤ w.v m₂ ∧
        ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (supNormOnBall A.F t W r w ≤ A.idealNorm W w ↔ r ^ N * w.v m₂ ≤ w.v m₁))

variable {vk}

theorem apply_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {u : SeminormPoint vk K} {ξ : Subalgebra vk.integer K} (hu : u.HasCenter ξ) {f : K}
    (hf : IsUnitIn ξ f) : u.v f = 1 := by
  have h := hu.2 f hf.1
  exact le_antisymm h.1 (not_lt.1 (fun hlt => h.2.1 hlt hf))

theorem supNormOnBall_le_idealNorm_of_isGaussPoint (hiff : CharacterizationByMonomialBounds vk) (hL : CubeTowers.AlgebraicLemmas vk) (hF : CubeTowers.FamilyLemmas vk) (hC : CubeTowers.LogTaylorCalculus vk) (hTS : TaylorMapsAreMutualSubstitutions vk)
    (hCB : WeightedBoundCommutes vk) (hGE : ExistsGaussPoint vk) (hGT : GaussPointMemTube vk) (hCond : NormConstantOnBallIff vk) (hWeightedBoundProperties : WeightedBoundProperties vk) (A : LocalizedFrame vk)
    (t W : IdealSheaf vk A.K) (z ζ : A.Point) (ht : A.IsStableIdeal t) (hW : A.IsStableIdeal W) (hz : z ∈ A.F.tube A.variety) (hg : A.c.IsGaussPoint z ζ)
    (hR : A.BallRadiusIsMonomialRoot t W ζ) : A.BallRadiusIsMonomialRoot t W z := by
  have hζ := hGT A z ζ hz hg
  obtain ⟨ξ, y₁, hCξ, hCy₁, hGξ, hGy₁, hDξ, m₁, hm₁, m₂, hm₂, N, hN, H⟩ := (hiff A t W ζ ht.1 hW.1 hζ).1 hR
  obtain ⟨hX, hMX, hoX, hMW, hVW, -, -, -, htubeW, -, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A hW
  obtain ⟨-, -, -, hMt, -, -, -, -, -, -, -⟩ := normalizedBlowup_isAdmissibleBlowup_and_tube_eq hL A ht
  obtain ⟨x₀, ⟨hx₀, hzx₀⟩, -⟩ := hL.model.centre hMW hz
  obtain ⟨y₀, ⟨hy₀, hzy₀⟩, -⟩ := hL.model.centre hMt hz
  have dW := hasLogCoordinates_descend_of_isGaussPoint hL hF A hW hz hg ⟨hx₀, hzx₀⟩ hCξ
  have dt := hasLogCoordinates_descend_of_isGaussPoint hL hF A ht hz hg ⟨hy₀, hzy₀⟩ hCy₁
  have hGx : HasLogCoordinates A.boundaryIdeal x₀ := dW.1 hGξ
  have hGy : HasLogCoordinates A.boundaryIdeal y₀ := dt.1 hGy₁
  have hPξ : IsPrincipalAt (pullback A.variety t) ξ := (hC.cn.dom ht.1 hW.1 hζ hCy₁ hCξ).1 hDξ
  have hD : Dominates x₀ y₀ :=
    (hC.cn.dom ht.1 hW.1 hz ⟨hy₀, hzy₀⟩ ⟨hx₀, hzx₀⟩).2 (dW.2.2.1 t ht hPξ)
  obtain ⟨m₁', hm₁', hu₁⟩ := dW.2.1 m₁ hm₁
  obtain ⟨m₂', hm₂', hu₂⟩ := dW.2.1 m₂ hm₂
  have hxξ : x₀ ≤ ξ := (hL.base.spec_iff.1 dW.2.2.2).2.1
  obtain ⟨C₀⟩ := hGy
  obtain ⟨l, hl, hkp, -, -, hsc, -⟩ := exists_isPresentationWordAt_normalizedBlowup hL hF A hW hx₀
  have hInvW : IsStable A.c A.variety W := ⟨hW.1.1, hW.1.2.1, hW.2⟩
  have hg2 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv z hz ζ hg W hInvW hW.1.2.2 x₀ hx₀ ξ hCξ.1 hzx₀ hCξ.2 l hl
  have hsb := (hL.standing_hypotheses.sb A.K A.j A.F A.variety A.variety A.c hMX hoX A.F.inv).2.2.2 W hW.1
  refine (hiff A t W z ht.1 hW.1 hz).2 ⟨x₀, y₀, ⟨hx₀, hzx₀⟩, ⟨hy₀, hzy₀⟩, dW.1 hGξ, ⟨C₀⟩, hD, m₁', hm₁', m₂', hm₂',
    N, hN, fun w hw => ?_⟩
  obtain ⟨R, hRx, hwR⟩ := hw.2.2
  rw [Set.mem_singleton_iff] at hRx
  subst hRx
  have hwX : w ∈ A.F.tube A.variety := by rw [← htubeW]; exact ⟨hw.1, hw.2.1, R, hx₀, hwR⟩
  obtain ⟨u, hgu⟩ := hGE A w hwX
  have hu := hGT A w u hwX hgu
  obtain ⟨x₁, ⟨hx₁, hux₁⟩, -⟩ := hL.model.centre hMW hu
  have hg1 := hF.gaussPointProperties.gen A.c hMX hoX A.F.inv w hwX u hgu W hInvW hW.1.2.2 R hx₀ x₁ hx₁ hwR hux₁ l hl
  have hx₁ξ : x₁ = ξ := eq_of_isGenericTranslate hL.base hg1.2 hg2.2
  subst hx₁ξ
  have hut : u ∈ A.F.tube {x₁} := ⟨hu.1, hu.2.1, x₁, rfl, hux₁⟩
  obtain ⟨Hle, Hiff⟩ := H u hut
  have hval : ∀ m' ∈ monomials A.boundaryIdeal R, u.v m' = w.v m' := by
    intro m' hm'
    rw [hg1.1 m' hm'.1]
    exact hF.gauss.scales (hF.gauss.isBoundedMulSeminorm_toFun_of_hasCenter hwR) hm'.1
      (hF.seriesExpansion_exists.word_scales l hkp (fun p hp => hsc p hp m' hm'))
  have hval2 : ∀ m ∈ monomials A.boundaryIdeal x₁, ∀ m' ∈ monomials A.boundaryIdeal R, IsUnitIn x₁ (m / m') → u.v m = w.v m' := by
    intro m hm m' hm' hU
    have e : m = m / m' * m' := by field_simp [hm'.2.1]
    rw [e, u.mul _ (hux₁.1 hU.1) _ (hux₁.1 (hxξ hm'.1)), apply_eq_one_of_isUnitIn hux₁ hU, one_mul, hval m' hm']
  have e₁ := hval2 m₁ hm₁ m₁' hm₁' hu₁
  have e₂ := hval2 m₂ hm₂ m₂' hm₂' hu₂
  have hnm : A.idealNorm W w = A.idealNorm W u := (hsb.1 hW) w hwX u hgu
  have hwy : IsCenterOnModel A.F t w y₀ := ⟨hy₀, hasCenter_of_dominates hwR hD⟩
  refine ⟨by rw [← e₁, ← e₂]; exact Hle, fun r hr0 hr1 => ?_⟩
  rw [← e₁, ← e₂, ← Hiff r hr0 hr1]
  exact ⟨supNormOnBall_le_idealNorm_at_gaussPoint hL hF hC hTS hCB hCond hWeightedBoundProperties A ht hW hwX hgu hu ⟨hx₀, hwR⟩ hwy hD C₀ hr0 hr1,
    supNormOnBall_le_idealNorm_of_le_at_gaussPoint hL hF hC hTS hWeightedBoundProperties A ht hW hwX hgu hu hwy C₀ hr0 hr1⟩

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.RhoCharacterization
