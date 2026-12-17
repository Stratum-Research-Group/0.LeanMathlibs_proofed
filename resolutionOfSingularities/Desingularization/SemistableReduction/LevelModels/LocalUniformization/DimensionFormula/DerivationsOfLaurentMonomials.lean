import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.LinearCoeffDerivation
open MvPowerSeries
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra
namespace Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem derivation_aeval {τz : Type} [Fintype τz] (D : Derivation k K K) (z : τz → K) (G : MvPolynomial τz k) :
    D (MvPolynomial.aeval z G) = ∑ t, MvPolynomial.aeval z (MvPolynomial.pderiv t G) * D (z t) := by
  classical
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p t hp =>
    have e1 : ∀ t', MvPolynomial.aeval z (MvPolynomial.pderiv t' (p * MvPolynomial.X t)) =
        MvPolynomial.aeval z (MvPolynomial.pderiv t' p) * z t + (if t' = t then MvPolynomial.aeval z p else 0) := by
      intro t'
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, MvPolynomial.aeval_X]
      by_cases h : t' = t
      · subst h; rw [MvPolynomial.pderiv_X_self, map_one, if_pos rfl]; ring
      · rw [MvPolynomial.pderiv_X_of_ne (Ne.symm h), map_zero, if_neg h]; ring
    simp only [e1, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    rw [add_comm]; congr 1; exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem derivation_units_mul (D : Derivation k K K) (u w : Kˣ) :
    D ((u * w : Kˣ) : K) = ((u * w : Kˣ) : K) * (D u / u + D w / w) := by
  rw [Units.val_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem derivation_units_inv (D : Derivation k K K) (u : Kˣ) : D ((u⁻¹ : Kˣ) : K) = ((u⁻¹ : Kˣ) : K) * (-(D u / u)) := by
  have h1 : D ((u : K) * ((u⁻¹ : Kˣ) : K)) = 0 := by rw [Units.mul_inv]; exact D.map_one_eq_zero
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hu := u.ne_zero
  rw [Units.val_inv_eq_inv_val] at h1 ⊢
  field_simp at h1 ⊢
  linear_combination h1

theorem derivation_units_zpow (D : Derivation k K K) (u : Kˣ) (n : ℤ) :
    D ((u ^ n : Kˣ) : K) = ((u ^ n : Kˣ) : K) * ((n : K) * (D u / u)) := by
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, derivation_units_mul, ih]
    have hm := (u ^ m).ne_zero
    push_cast
    field_simp
  | pred m ih =>
    rw [zpow_sub_one, derivation_units_mul, ih, derivation_units_inv]
    have hm := (u ^ m).ne_zero
    have hu := u.ne_zero
    push_cast
    have hu' : (u : K) ^ (-(m : ℤ)) ≠ 0 := zpow_ne_zero _ hu
    field_simp
    ring

theorem derivation_units_prod {ι : Type} (D : Derivation k K K) (s : Finset ι) (f : ι → Kˣ) :
    D ((∏ i ∈ s, f i : Kˣ) : K) = ((∏ i ∈ s, f i : Kˣ) : K) * ∑ i ∈ s, D (f i) / f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, derivation_units_mul, ih, Finset.sum_insert ha]
    have h1 := (∏ i ∈ s, f i).ne_zero
    have h2 := (f a).ne_zero
    rw [Units.val_mul]
    field_simp

theorem derivation_laurentMonomial (D : Derivation k K K) {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) :
    D (laurentMonomial e a) = laurentMonomial e a * ∑ i, (a i : K) * (D (e i) / e i) := by
  unfold laurentMonomial
  rw [derivation_units_prod]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [derivation_units_zpow]
  have := (e i ^ a i).ne_zero
  field_simp
end Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.JacobianParameters
