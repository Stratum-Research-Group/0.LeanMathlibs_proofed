import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.FrobeniusConditions.CenterCondition
open MvPolynomial
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction

section
variable {O : Type u} [CommRing O] (γ : O)

noncomputable abbrev twoVariablePolynomial : MvPolynomial (Fin 2) O := X 0 * X 1 - C γ

theorem map_reduction (F : MvPolynomial (Fin 2) O) :
    ∃ (n : ℕ) (G : Polynomial O), twoVariablePolynomial γ ∣ X 0 ^ n * F - Polynomial.aeval (X 0 : MvPolynomial (Fin 2) O) G := by
  induction F using MvPolynomial.induction_on with
  | C a => exact ⟨0, Polynomial.C a, by simp [MvPolynomial.algebraMap_eq]⟩
  | add F₁ F₂ h₁ h₂ =>
    obtain ⟨n₁, G₁, q₁, e₁⟩ := h₁
    obtain ⟨n₂, G₂, q₂, e₂⟩ := h₂
    refine ⟨n₁ + n₂, Polynomial.X ^ n₂ * G₁ + Polynomial.X ^ n₁ * G₂, X 0 ^ n₂ * q₁ + X 0 ^ n₁ * q₂, ?_⟩
    simp only [map_add, map_mul, map_pow, Polynomial.aeval_X]
    linear_combination X 0 ^ n₂ * e₁ + X 0 ^ n₁ * e₂
  | mul_X F i h =>
    obtain ⟨n, G, q, e⟩ := h
    fin_cases i
    · refine ⟨n, G * Polynomial.X, q * X 0, ?_⟩
      simp only [map_mul, Polynomial.aeval_X, Fin.zero_eta]
      linear_combination X 0 * e
    · refine ⟨n + 1, Polynomial.C γ * G, X 0 * X 1 * q + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) O) G, ?_⟩
      simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, Fin.mk_one]
      linear_combination X 0 * X 1 * e

noncomputable abbrev quotientMap : MvPolynomial (Fin 2) O →ₐ[O] MvPolynomial (Fin 2) O := aeval ![0, X 1]

theorem X_zero_dvd_sub (Q : MvPolynomial (Fin 2) O) : (X 0 : MvPolynomial (Fin 2) O) ∣ Q - quotientMap Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add F₁ F₂ h₁ h₂ =>
    rw [map_add, add_sub_add_comm]; exact dvd_add h₁ h₂
  | mul_X F i h =>
    obtain ⟨q, e⟩ := h
    fin_cases i
    · exact ⟨F, by simp [mul_comm]⟩
    · refine ⟨q * X 1, ?_⟩
      simp only [map_mul, aeval_X, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      linear_combination X 1 * e

theorem dvd_of_X_zero_mul_dvd [IsDomain O] (hγ : γ ≠ 0) {H : MvPolynomial (Fin 2) O} (h : twoVariablePolynomial γ ∣ X 0 * H) : twoVariablePolynomial γ ∣ H := by
  obtain ⟨Q, e⟩ := h
  have h1 := congrArg quotientMap e
  simp only [map_mul, map_sub, aeval_X, Matrix.cons_val_zero, zero_mul, zero_sub, aeval_C, MvPolynomial.algebraMap_eq] at h1
  have h2 : quotientMap Q = 0 := by
    have h3 : (C γ : MvPolynomial (Fin 2) O) ≠ 0 := by rwa [Ne, C_eq_zero]
    have h4 : (C γ : MvPolynomial (Fin 2) O) * quotientMap Q = 0 := by linear_combination h1
    exact (mul_eq_zero.1 h4).resolve_left h3
  obtain ⟨Q', e'⟩ := X_zero_dvd_sub Q
  rw [h2, sub_zero] at e'
  refine ⟨Q', mul_left_cancel₀ (X_ne_zero (R := O) (0 : Fin 2)) ?_⟩
  rw [e, e']; ring

theorem dvd_of_pow_mul_dvd [IsDomain O] (hγ : γ ≠ 0) (n : ℕ) {H : MvPolynomial (Fin 2) O} (h : twoVariablePolynomial γ ∣ X 0 ^ n * H) : twoVariablePolynomial γ ∣ H := by
  induction n with
  | zero => simpa using h
  | succ n ih => exact ih (dvd_of_X_zero_mul_dvd γ hγ (by rw [← mul_assoc, ← pow_succ']; exact h))

end

theorem ker_semistable {O V : Type u} [CommRing O] [CommRing V] [IsDomain V] [Algebra O V] (x y : V) (γ : O)
    (e : x * y = algebraMap O V γ) (hγ : algebraMap O V γ ≠ 0) (hx : Transcendental O x) (F : MvPolynomial (Fin 2) O) :
    aeval ![x, y] F = 0 ↔ twoVariablePolynomial γ ∣ F := by
  have hg : aeval ![x, y] (twoVariablePolynomial γ) = 0 := by simp [e]
  constructor
  · intro hF
    have hinj : Function.Injective (algebraMap O V) := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      have := (transcendental_iff.1 hx) (Polynomial.C a) (by simpa using ha)
      simpa using this
    have : IsDomain O := hinj.isDomain
    obtain ⟨n, G, q, h⟩ := map_reduction γ F
    have h1 := congrArg (aeval ![x, y]) h
    rw [map_sub, map_mul, map_mul, hF, hg, mul_zero, zero_mul, zero_sub, neg_eq_zero, ← Polynomial.aeval_algHom_apply] at h1
    have h2 : G = 0 := (transcendental_iff.1 hx) G (by simpa using h1)
    rw [h2, map_zero, sub_zero] at h
    exact dvd_of_pow_mul_dvd γ (fun h0 => hγ (by rw [h0, map_zero])) n ⟨q, h⟩
  · rintro ⟨q, rfl⟩
    rw [map_mul, hg, zero_mul]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.AlgClosedReduction
