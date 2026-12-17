import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.StableDegreeData
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]
variable {A : LocalizedFrame vk} {s W' g₁ g₂ : IdealSheaf vk A.K} {ν : ℕ} {D : ℕ → IdealSheaf vk A.K} {d : ℕ → ℕ}

lemma idealNorm_pos (C : LogTaylorCalculus vk) {J : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) (hJ : A.IsStableIdeal J) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) : 0 < A.idealNorm J x :=
  ((C.num A.K A.j A.F s J hs.1 hJ.1 x hx).2 hG).2.1

lemma isMaxUpTo_idealNorm_combinedPowSum_supNormOnBall (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) (h2 : 0 < A.idealNorm g₂ x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) :
    IsMaxUpTo (A.idealNorm (combinedPowSum s g₁ g₂ ν D d) x) (fun n => (A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν) ^ ν.factorial *
      (maxTaylorCoeffNorm A.F s W' n x ^ (ν.factorial / n) * supNormOnBall A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ^
        (ν.factorial - ν.factorial / n))) ν := by
  refine (isMaxUpTo_idealNorm_combinedPowSum L C S hx hG).congr fun n _ => ?_
  beta_reduce
  rw [idealNorm_combinedIdeal L C S hx hG h2 h12]
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  set M := ν.factorial
  have hP : A.idealNorm s x ^ partialDegreeSum d ν * maxTaylorCoeffNorm A.F s W' n x * A.idealNorm g₂ x ^ ν = P * maxTaylorCoeffNorm A.F s W' n x := by ring
  have hM : M = M / n + (M - M / n) := by have := Nat.div_le_self M n; omega
  rw [hP, mul_pow, mul_pow]
  conv_rhs => rw [hM, pow_add]
  rw [← hM]; ring

lemma supNormOnBall_le_iff_le (L : AlgebraicLemmas vk) (C : LogTaylorCalculus vk) (S : StableDegreeData A s W' g₁ g₂ ν D d) {x : A.Point} (hx : x ∈ A.F.tube A.variety)
    (hG : HasLogCoordinatesAtCenter A.F s x) (h12 : A.idealNorm g₁ x ≤ A.idealNorm g₂ x) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hab : Λ ^ ν.factorial * A.idealNorm (combinedPowSum s g₁ g₂ ν D d) x = A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) x) {r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : supNormOnBall A.F s W' r x ≤ supNormOnBall A.F s W' (A.idealNorm g₁ x / A.idealNorm g₂ x) x ↔ r ≤ Λ := by
  have h2 : 0 < A.idealNorm g₂ x := idealNorm_pos C S.hs S.h2 hx hG
  have hs0 : 0 < A.idealNorm s x := idealNorm_pos C S.hs S.hs hx hG
  set t := A.idealNorm g₁ x / A.idealNorm g₂ x
  have ht0 : 0 ≤ t := div_nonneg (idealNorm_nonneg L S.h1 hx) h2.le
  have ht1 : t ≤ 1 := (div_le_one h2).2 h12
  obtain ⟨hDnn, hν', hD0, hrmax⟩ := maxTaylorCoeffNorm_bounds_of_hasLogCoordinatesAtCenter C S hx hG
  set Z := supNormOnBall A.F s W' t x
  have hZ : 0 < Z := by
    have := (hrmax t ht0 ht1).1 0
    simp only [pow_zero, mul_one] at this
    exact hD0.trans_le this
  set P := A.idealNorm s x ^ partialDegreeSum d ν * A.idealNorm g₂ x ^ ν
  have hP : 0 < P := by positivity
  set M := ν.factorial
  have hMpos : 0 < M := Nat.factorial_pos ν
  have hb := isMaxUpTo_idealNorm_combinedPowSum_supNormOnBall L C S hx hG h2 h12
  have ha : A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) x = P ^ M * Z ^ M := by
    rw [idealNorm_combinedIdealFactorialPow L C S hx, idealNorm_combinedIdeal L C S hx hG h2 h12, mul_pow]
  have hbpos : 0 < A.idealNorm (combinedPowSum s g₁ g₂ ν D d) x := by
    refine lt_of_lt_of_le ?_ (hb.apply_le (Nat.zero_le ν))
    simp only [Nat.div_zero, pow_zero, one_mul, Nat.sub_zero]
    positivity
  have hdvd : ∀ n, 1 ≤ n → n ≤ ν → n ∣ M := fun n h1 hn => Nat.dvd_factorial h1 hn
  have hc := pow_mul_le_iff_le_one_and_forall_pow_mul_le (r := r) hDnn hZ hP hMpos hdvd hb hr0
  rw [← ha] at hc
  have e1 : r ≤ Λ ↔ r ^ M * A.idealNorm (combinedPowSum s g₁ g₂ ν D d) x ≤ A.idealNorm (combinedIdealFactorialPow s g₁ g₂ ν D d) x := by
    rw [← hab, mul_le_mul_iff_of_pos_right hbpos, pow_le_pow_iff_left₀ hr0 hΛ hMpos.ne']
  rw [e1, hc, sup_le_iff_forall_pow_mul_le hr0 hr1 (hrmax r hr0 hr1).1 (hrmax r hr0 hr1).2 ?_ hDnn hν']
  · exact ⟨fun h => ⟨hr1, h⟩, fun h => h.2⟩
  · have := (hrmax t ht0 ht1).1 0
    simpa using this

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.ExistsLambdaRadius
