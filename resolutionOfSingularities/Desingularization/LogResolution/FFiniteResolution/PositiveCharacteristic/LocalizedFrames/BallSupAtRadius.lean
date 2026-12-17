import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.BallSupRatio
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma isDominatedAt_self (C : OrderCalculus k) (hs : A.IsStable s) {w : A.Point} (hw : w ∈ A.F.tube A.space) (hG : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s s w :=
  ((C.see.ops A s s s hs.1 hs.1 hs.1 w hw).2.2.2.2.2 hG).1

theorem exists_point_ballSup_eq_at_radius (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {w : A.Point} (hw : w ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s w) (hse1 : A.IsDominatedAt s g₁ w) (hse2 : A.IsDominatedAt s g₂ w) (h12 : A.idealNorm g₁ w ≤ A.idealNorm g₂ w) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hab : Λ ^ ν.factorial * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w) :
    0 < Λ ∧ Λ ≤ 1 ∧ A.idealNorm g₁ w / A.idealNorm g₂ w ≤ Λ ∧
    ballSup A.F s W' Λ w = ballSup A.F s W' (A.idealNorm g₁ w / A.idealNorm g₂ w) w ∧
    ∃ η ∈ A.F.tube A.space, (∀ J, A.F.IsAdmissibleIdeal A.space J → A.idealNorm J η = ballSup A.F s J Λ w) ∧
      A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) w ∧
      A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w ∧
      A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) η ≤ A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := by
  have h2 : 0 < A.idealNorm g₂ w := idealNorm_pos C S.hs S.h2 hw hG
  have hs0 : 0 < A.idealNorm s w := idealNorm_pos C S.hs S.hs hw hG
  set t := A.idealNorm g₁ w / A.idealNorm g₂ w with htdef
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hw) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hw hG
  set Z := ballSup A.F s W' t w with hZdef
  have hZ : 0 < Z := by
    have h0 := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at h0
    exact hD0.trans_le h0
  set P := A.idealNorm s w ^ partialDegreeSum d ν * A.idealNorm g₂ w ^ ν with hPdef
  have hP : 0 < P := by positivity
  set M := ν.factorial with hMdef
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hw hG h2 h12
  have ha : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w = P ^ M * Z ^ M := by
    rw [idealNorm_radicalPowIdeal L C S hw, idealNorm_radicalSumIdeal L C S hw hG h2 h12, mul_pow]
  have hapos : 0 < A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w := by rw [ha]; positivity
  have hab_le : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) w ≤ A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := by
    refine le_of_eq_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    exact ha
  have hbpos : 0 < A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) w := hapos.trans_le hab_le
  have hΛpos : 0 < Λ := by
    rcases hΛ.eq_or_lt with h | h
    · rw [← h, zero_pow hMpos.ne', zero_mul] at hab
      linarith
    · exact h
  have hΛ1 : Λ ≤ 1 := by
    have hM1 : Λ ^ M ≤ 1 := by
      by_contra hc
      have hlt := mul_lt_mul_of_pos_right (not_le.mp hc) hbpos
      linarith
    exact (pow_le_one_iff_of_nonneg hΛ hMpos.ne').1 hM1
  have htΛ : t ≤ Λ := (ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab ht0 ht1).1 le_rfl
  have hmono := ((C.num A.K A.j A.F s W' S.hs.1 S.hW.1 w hw).2 hG).2.2.2.2.2.2.2.1
  have hBΛ : ballSup A.F s W' Λ w = Z :=
    le_antisymm ((ballSup_le_ballSup_ratio_iff_le L C S hw hG h12 hΛ hab hΛ hΛ1).2 le_rfl) (hmono t Λ ht0 htΛ hΛ1)
  refine ⟨hΛpos, hΛ1, htΛ, hBΛ, ?_⟩
  obtain ⟨η, hη, hGη, hJ⟩ := exists_point_idealNorm_eq_ballSup C S.hs hw hG hΛ hΛ1
  have hsη : A.idealNorm s η = A.idealNorm s w :=
    (hJ s S.hs.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.hs hw (isDominatedAt_self C S.hs hw hG) hΛ hΛ1)
  have h1η : A.idealNorm g₁ η = A.idealNorm g₁ w := (hJ g₁ S.h1.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.h1 hw hse1 hΛ hΛ1)
  have h2η : A.idealNorm g₂ η = A.idealNorm g₂ w := (hJ g₂ S.h2.1).1.trans (ballSup_eq_idealNorm_of_isDominatedAt C S.hs S.h2 hw hse2 hΛ hΛ1)
  have h2η' : 0 < A.idealNorm g₂ η := h2η ▸ h2
  have h12η : A.idealNorm g₁ η ≤ A.idealNorm g₂ η := h1η ▸ h2η ▸ h12
  have hZη : ballSup A.F s W' (A.idealNorm g₁ η / A.idealNorm g₂ η) η = Z := by
    rw [h1η, h2η, ← htdef, (hJ W' S.hW.1).2 t ht0 ht1, max_eq_left htΛ, hBΛ]
  have hcη : A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) η = A.idealNorm (radicalSumIdeal s g₁ g₂ ν D d) w := by
    rw [idealNorm_radicalSumIdeal L C S hη hGη h2η' h12η, idealNorm_radicalSumIdeal L C S hw hG h2 h12, hZη, hsη, h2η]
  refine ⟨η, hη, fun J hJ' => (hJ J hJ').1, hcη, by rw [idealNorm_radicalPowIdeal L C S hη, idealNorm_radicalPowIdeal L C S hw, hcη], ?_⟩
  have hbη := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hη hGη h2η' h12η
  rw [hZη, hsη, h2η] at hbη
  obtain ⟨hDnnη, -, -, hrmaxη⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hη hGη
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := (pow_mul_le_pow_mul_pow_iff (r := Λ) hDnnη hZ hP hMpos hdvd hbη hΛ).2 ⟨hΛ1, fun n _ _ => by
    have hn := (hrmaxη Λ hΛ hΛ1).1 n
    rw [(hJ W' S.hW.1).2 Λ hΛ hΛ1, max_self, hBΛ] at hn
    linarith [mul_comm (Λ ^ n) (maxDerivNorm A.F s W' n η)]⟩
  rw [← ha, ← hab] at hc
  exact le_of_mul_le_mul_left hc (by positivity)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
