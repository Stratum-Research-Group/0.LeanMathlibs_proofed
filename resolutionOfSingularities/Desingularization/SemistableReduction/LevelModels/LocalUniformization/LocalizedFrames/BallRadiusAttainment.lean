import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallSupNormBounds
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A : LocalizedFrame vk} {s W' g₁ g₂ : IdealSheaf vk A.K} {ν : ℕ} {D : ℕ → IdealSheaf vk A.K} {d : ℕ → ℕ}

lemma boundsIdealAt_self (C : LogTaylorCalculus vk) (hs : A.IsStableIdeal s) {w : A.Point} (hw : w ∈ A.F.tube A.variety) (hG : HasLogCoordinatesAtCenter A.F s w) : A.BoundsIdealAt s s w :=
  ((C.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 hG).1

theorem lambda_pos_and_exists_point_attaining (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {w : A.Point} (hw : w ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s w) (hse1 : A.BoundsIdealAt s g₁ w) (hse2 : A.BoundsIdealAt s g₂ w) (h12 : A.idealNorm g₁ w ≤ A.idealNorm g₂ w) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hab : Λ ^ ν.factorial * A.idealNorm (combinedPowSum s g₁ g₂ ν D d) w = A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) w) :
    0 < Λ ∧ Λ ≤ 1 ∧ A.idealNorm g₁ w / A.idealNorm g₂ w ≤ Λ ∧
    supNormOnBall A.F s W' Λ w = supNormOnBall A.F s W' (A.idealNorm g₁ w / A.idealNorm g₂ w) w ∧
    ∃ η ∈ A.F.tube A.variety, (∀ J, A.F.IsAdmissibleIdeal A.variety J → A.idealNorm J η = supNormOnBall A.F s J Λ w) ∧
      A.idealNorm (combinedIdeal s g₁ g₂ ν D d) η = A.idealNorm (combinedIdeal s g₁ g₂ ν D d) w ∧
      A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) η = A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) w ∧
      A.idealNorm (combinedPowSum s g₁ g₂ ν D d) η ≤ A.idealNorm (combinedPowSum s g₁ g₂ ν D d) w := by
  have h2 : 0 < A.idealNorm g₂ w := idealNorm_pos C S.hs S.h2 hw hG
  have hs0 : 0 < A.idealNorm s w := idealNorm_pos C S.hs S.hs hw hG
  set t := A.idealNorm g₁ w / A.idealNorm g₂ w with htdef
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hw) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxTaylorCoeffNorm_bounds_of_hasLogCoordinatesAtCenter C S hw hG
  set Z := supNormOnBall A.F s W' t w with hZdef
  have hZ : 0 < Z := by
    have := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at this
    exact hD0.trans_le this
  set P := A.idealNorm s w ^ partialDegreeSum d ν * A.idealNorm g₂ w ^ ν with hPdef
  have hP : 0 < P := by positivity
  set M := ν.factorial with hMdef
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxUpTo_idealNorm_combinedPowSum_supNormOnBall L C S hw hG h2 h12
  have ha : A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) w = P ^ M * Z ^ M := by
    rw [idealNorm_combinedIdealFactorialPow L C S hw, idealNorm_combinedIdeal L C S hw hG h2 h12, mul_pow]
  have hapos : 0 < A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) w := by rw [ha]; positivity
  have hab_le : A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) w ≤ A.idealNorm (combinedPowSum s g₁ g₂ ν D d) w := by
    refine le_of_eq_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]; exact ha
  have hbpos : 0 < A.idealNorm (combinedPowSum s g₁ g₂ ν D d) w := hapos.trans_le hab_le
  have hΛpos : 0 < Λ := by
    rcases hΛ.eq_or_lt with h | h
    · rw [← h, zero_pow hMpos.ne', zero_mul] at hab; linarith
    · exact h
  have hΛ1 : Λ ≤ 1 := by
    have : Λ ^ M ≤ 1 := by
      by_contra hc
      have := mul_lt_mul_of_pos_right (not_le.mp hc) hbpos
      linarith
    exact (pow_le_one_iff_of_nonneg hΛ hMpos.ne').1 this
  have htΛ : t ≤ Λ := (supNormOnBall_le_iff_le L C S hw hG h12 hΛ hab ht0 ht1).1 le_rfl
  have hmono := ((C.num A.K A.j A.F s W' S.hs.1 S.hW.1 w hw).2 hG).2.2.2.2.2.2.2.1
  have hBΛ : supNormOnBall A.F s W' Λ w = Z :=
    le_antisymm ((supNormOnBall_le_iff_le L C S hw hG h12 hΛ hab hΛ hΛ1).2 le_rfl) (hmono t Λ ht0 htΛ hΛ1)
  refine ⟨hΛpos, hΛ1, htΛ, hBΛ, ?_⟩
  obtain ⟨η, hη, hGη, hJ⟩ := exists_idealNorm_eq_supNormOnBall C S.hs hw hG hΛ hΛ1
  have hsη : A.idealNorm s η = A.idealNorm s w :=
    (hJ s S.hs.1).1.trans (supNormOnBall_eq_idealNorm_of_boundsIdealAt C S.hs S.hs hw (boundsIdealAt_self C S.hs hw hG) hΛ hΛ1)
  have h1η : A.idealNorm g₁ η = A.idealNorm g₁ w := (hJ g₁ S.h1.1).1.trans (supNormOnBall_eq_idealNorm_of_boundsIdealAt C S.hs S.h1 hw hse1 hΛ hΛ1)
  have h2η : A.idealNorm g₂ η = A.idealNorm g₂ w := (hJ g₂ S.h2.1).1.trans (supNormOnBall_eq_idealNorm_of_boundsIdealAt C S.hs S.h2 hw hse2 hΛ hΛ1)
  have h2η' : 0 < A.idealNorm g₂ η := h2η ▸ h2
  have h12η : A.idealNorm g₁ η ≤ A.idealNorm g₂ η := h1η ▸ h2η ▸ h12
  have hZη : supNormOnBall A.F s W' (A.idealNorm g₁ η / A.idealNorm g₂ η) η = Z := by
    rw [h1η, h2η, ← htdef, (hJ W' S.hW.1).2 t ht0 ht1, max_eq_left htΛ, hBΛ]
  have hcη : A.idealNorm (combinedIdeal s g₁ g₂ ν D d) η = A.idealNorm (combinedIdeal s g₁ g₂ ν D d) w := by
    rw [idealNorm_combinedIdeal L C S hη hGη h2η' h12η, idealNorm_combinedIdeal L C S hw hG h2 h12, hZη, hsη, h2η]
  refine ⟨η, hη, fun J hJ' => (hJ J hJ').1, hcη, by rw [idealNorm_combinedIdealFactorialPow L C S hη, idealNorm_combinedIdealFactorialPow L C S hw, hcη], ?_⟩
  have hbη := isMaxUpTo_idealNorm_combinedPowSum_supNormOnBall L C S hη hGη h2η' h12η
  rw [hZη, hsη, h2η] at hbη
  obtain ⟨hDnnη, -, -, hrmaxη⟩ := maxTaylorCoeffNorm_bounds_of_hasLogCoordinatesAtCenter C S hη hGη
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := (pow_mul_le_iff_le_one_and_forall_pow_mul_le (r := Λ) hDnnη hZ hP hMpos hdvd hbη hΛ).2 ⟨hΛ1, fun n _ _ => by
    have := (hrmaxη Λ hΛ hΛ1).1 n
    rw [(hJ W' S.hW.1).2 Λ hΛ hΛ1, max_self, hBΛ] at this
    linarith [mul_comm (Λ ^ n) (maxTaylorCoeffNorm A.F s W' n η)]⟩
  rw [← ha, ← hab] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
