import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.FFiniteCharPos
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadicalIdeals
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable {A : LocalizedFrame k} {s W' g₁ g₂ : IdealSheaf k A.K} {ν : ℕ} {D : ℕ → IdealSheaf k A.K} {d : ℕ → ℕ}

lemma idealNorm_pos (C : OrderCalculus k) {J : IdealSheaf k A.K} (hs : A.IsStable s) (hJ : A.IsStable J) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) : 0 < A.idealNorm J x :=
  ((C.num A.K A.j A.F s J hs.1 hJ.1 x hx).2 hG).2.1

lemma isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    IsMaxOfRange (A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) ^ ν.factorial *
      (maxDerivNorm A.F s W' n x ^ (ν.factorial / n) * ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ^
        (ν.factorial - ν.factorial / n))) ν := by
  refine (isMaxOfRange_idealNorm_radicalDenomIdeal L C S hx hG).congr fun n _ => ?_
  beta_reduce
  rw [idealNorm_radicalSumIdeal L C S hx hG h2 h12]
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  set M := ν.factorial
  have hP : A.idealNorm s x ^ partialDegreeSum d ν * maxDerivNorm A.F s W' n x * A.idealNorm g₂ x ^ ν = P * maxDerivNorm A.F s W' n x := by ring
  have hM : M = M / n + (M - M / n) := by have := Nat.div_le_self M n; omega
  rw [hP, mul_pow, mul_pow]
  conv_rhs => rw [hM, pow_add]
  rw [← hM]; ring

lemma ballSup_le_ballSup_ratio_iff_le (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (S : RadicalHypotheses A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.space)
    (hG : IsLogRegularAtCenter A.F s x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hab : Λ ^ ν.factorial * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x = A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : ballSup A.F s W' r x ≤ ballSup A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ↔ r ≤ Λ := by
  have h2 : 0 < A.idealNorm g₂ x := idealNorm_pos C S.hs S.h2 hx hG
  have hs0 : 0 < A.idealNorm s x := idealNorm_pos C S.hs S.hs hx hG
  set t := A.idealNorm g₁ x / A.idealNorm g₂ x
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hx) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxDerivNorm_nonneg_and_ballSup_eq_sup C S hx hG
  set Z := ballSup A.F s W' t x
  have hZ : 0 < Z := by
    have := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at this
    exact hD0.trans_le this
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  have hP : 0 < P := by positivity
  set M := ν.factorial
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxOfRange_idealNorm_radicalDenomIdeal_ballSup L C S hx hG h2 h12
  have ha : A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x = P ^ M * Z ^ M := by
    rw [idealNorm_radicalPowIdeal L C S hx, idealNorm_radicalSumIdeal L C S hx hG h2 h12, mul_pow]
  have hbpos : 0 < A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x := by
    refine lt_of_lt_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    positivity
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := pow_mul_le_pow_mul_pow_iff (r := r) hDnn hZ hP hMpos hdvd hb hr0
  rw [← ha] at hc
  have e1 : r ≤ Λ ↔ r ^ M * A.idealNorm (radicalDenomIdeal s g₁ g₂ ν D d) x ≤ A.idealNorm (radicalPowIdeal s g₁ g₂ ν D d) x := by
    rw [← hab, mul_le_mul_iff_of_pos_right hbpos, pow_le_pow_iff_left₀ hr0 hΛ hMpos.ne']
  rw [e1, hc, sup_le_iff_pow_mul_le hr0 hr1 (hrmax r hr0 hr1).1 (hrmax r hr0 hr1).2 ?_ hDnn hν']
  · exact ⟨fun h => ⟨hr1, h⟩, fun h => h.2⟩
  · have := (hrmax t ht0 ht1).1 0
    simpa using this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsLambdaRadius
