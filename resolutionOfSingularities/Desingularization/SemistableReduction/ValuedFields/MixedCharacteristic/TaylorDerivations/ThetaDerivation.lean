import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TaylorDerivations.AdmissibleAlgebra
open scoped NNReal

namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra

theorem thetaDerivation_eq_zero {k L S ι : Type*} [Field k] [Field L] [CharZero L] [Algebra k L] [CommRing S]
    [Algebra k S] (t : ι → L) (halg : ∀ h : L, IsAlgebraic (Algebra.adjoin k (Set.range t)) h)
    (θ : L →ₐ[k] S) (Δ : L →ₗ[k] S) (hΔ : ∀ a b, Δ (a * b) = θ a * Δ b + θ b * Δ a)
    (h0 : ∀ i, Δ (t i) = 0) (h : L) : Δ h = 0 := by
  let _ : Algebra L S := θ.toRingHom.toAlgebra
  exact derivation_eq_zero t halg (Derivation.mk' Δ hΔ) h0 h

open MvPowerSeries

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [CharZero L] {v : Valuation L ℝ≥0} {n : ℕ}
  {t : Fin n → L} {E : ℝ≥0} {d : Fin n → Derivation k L L}

theorem AdmissibleAlgebraData.theta_derivative (G : AdmissibleAlgebraData v t E d) (θ : L →ₐ[k] MvPowerSeries (Fin n) L)
    (hθ : ∀ i, θ (t i) = C (t i) * (1 + X i)) (i : Fin n) (h : L) :
    θ (d i h) = (1 + X i) * MvPowerSeries.pderiv (R := L) i (θ h) := by
  let Δ : L →ₗ[k] MvPowerSeries (Fin n) L :=
    θ.toLinearMap ∘ₗ (d i).toLinearMap -
      (LinearMap.mulLeft k (1 + X i : MvPowerSeries (Fin n) L)) ∘ₗ
        ((MvPowerSeries.pderiv (R := L) i).toLinearMap.restrictScalars k) ∘ₗ θ.toLinearMap
  have hΔ : ∀ x, Δ x = θ (d i x) - (1 + X i) * MvPowerSeries.pderiv (R := L) i (θ x) := fun _ => rfl
  have := thetaDerivation_eq_zero t G.alg θ Δ (fun a b => by
    simp only [hΔ, Derivation.leibniz, map_add, map_mul, smul_eq_mul]; ring) (fun j => by
    rw [hΔ, G.dual, hθ, Derivation.leibniz, pderiv_C, map_add, pderiv_one, smul_zero, add_zero,
      zero_add, smul_eq_mul]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, hθ, pderiv_X_self]; ring
    · rw [if_neg hij, pderiv_X_of_ne (Ne.symm hij)]; simp) h
  rw [hΔ] at this
  exact sub_eq_zero.1 this

theorem AdmissibleAlgebraData.coeff_recursion (G : AdmissibleAlgebraData v t E d) (θ : L →ₐ[k] MvPowerSeries (Fin n) L)
    (hθ : ∀ i, θ (t i) = C (t i) * (1 + X i)) (i : Fin n) (h : L) (j : ℕ) :
    coeff (Finsupp.single i j) (θ (d i h)) =
      (j + 1) * coeff (Finsupp.single i (j + 1)) (θ h) + j * coeff (Finsupp.single i j) (θ h) := by
  rw [G.theta_derivative θ hθ, add_mul, one_mul, map_add, coeff_pderiv, ← Finsupp.single_add,
    Finsupp.single_eq_same, mul_comm]
  congr 1
  cases j with
  | zero => simp [coeff_zero_X_mul]
  | succ j =>
    rw [add_comm j 1, Finsupp.single_add, X_def, coeff_add_monomial_mul, one_mul, coeff_pderiv,
      ← Finsupp.single_add, Finsupp.single_eq_same, add_comm j 1, mul_comm, ← Finsupp.single_add]
    push_cast; ring

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TaylorAlgebra
