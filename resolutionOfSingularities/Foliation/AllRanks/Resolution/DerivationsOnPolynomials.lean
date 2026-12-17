import Foliation.AllRanks.Resolution.InvariantChartStatementsAnyUniverse

universe u

noncomputable section

namespace Foliation.AllRanks.Resolution

open Polynomial Resolution

variable {M : Type u} [CommRing M]

set_option backward.isDefEq.respectTransparency false in
theorem derivationCoeffwise_monomial (D : IntDerivation M) (n : ℕ) (a : M) :
    derivationCoeffwise D (monomial n a) = monomial n (D a) := by
  simp only [derivationCoeffwise]
  ext k
  simp [PolynomialModule.equivPolynomialSelf, coeff_monomial]

theorem derivationCoeffwise_coeff (D : IntDerivation M) (p : M[X]) (n : ℕ) : (derivationCoeffwise D p).coeff n = D (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [_root_.map_add, hp, hq]
  | monomial k a =>
    rw [derivationCoeffwise_monomial]
    simp only [Polynomial.coeff_monomial_apply]
    split_ifs <;> simp

theorem derivationCoeffwise_constant (D : IntDerivation M) (a : M) : derivationCoeffwise D (C a) = C (D a) := by
  rw [← monomial_zero_left, derivationCoeffwise_monomial, monomial_zero_left]

theorem derivationCoeffwise_X (D : IntDerivation M) : derivationCoeffwise D (X : M[X]) = 0 := by
  ext n
  simp only [derivationCoeffwise_coeff, coeff_X, coeff_zero]
  split_ifs <;> simp

theorem apply_eval_eq_eval_derivationCoeffwise_add_derivative_mul (D : IntDerivation M) (p : M[X]) (g : M) :
    D (p.eval g) = (derivationCoeffwise D p).eval g + (derivative p).eval g * D g := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [eval_add, _root_.map_add, hp, hq]; ring
  | monomial n a =>
    rw [derivationCoeffwise_monomial]
    simp only [eval_monomial, derivative_monomial]
    rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem derivationCoeffwise_derivative (D : IntDerivation M) (p : M[X]) :
    derivationCoeffwise D (derivative p) = derivative (derivationCoeffwise D p) := by
  ext n
  simp only [derivationCoeffwise_coeff, coeff_derivative]
  rw [Derivation.leibniz]
  simp
  ring

theorem act_brk_of_commutators (Δ : DerivationDatum M)
    (h : ∀ i j f, Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f) = ∑ k, Δ.structConst i j k * Δ.derivation k f)
    (a b : Fin Δ.rank → M) (f : M) :
    Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f) := by
  have e1 : ∀ a b : Fin Δ.rank → M, Δ.action a (Δ.action b f) =
      (∑ i, ∑ j, a i * b j * Δ.derivation i (Δ.derivation j f)) + ∑ j, Δ.action a (b j) * Δ.derivation j f := by
    intro a b
    simp only [DerivationDatum.action, _root_.map_sum, Derivation.leibniz, smul_eq_mul, Finset.mul_sum, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  have e2 : Δ.action (Δ.bracket a b) f = (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f) +
      (∑ k, Δ.action a (b k) * Δ.derivation k f) - ∑ k, Δ.action b (a k) * Δ.derivation k f := by
    show ∑ k, Δ.bracket a b k * Δ.derivation k f = _
    simp only [DerivationDatum.bracket, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have key : (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f) =
      (∑ i, ∑ j, a i * b j * Δ.derivation i (Δ.derivation j f)) - ∑ i, ∑ j, b i * a j * Δ.derivation i (Δ.derivation j f) := by
    calc (∑ k, (∑ i, ∑ j, a i * b j * Δ.structConst i j k) * Δ.derivation k f)
        = ∑ k, ∑ i, ∑ j, a i * b j * (Δ.structConst i j k * Δ.derivation k f) := by
          simp only [Finset.sum_mul]
          exact Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl
            (fun i _ => Finset.sum_congr rfl (fun j _ => by ring)))
      _ = ∑ i, ∑ j, ∑ k, a i * b j * (Δ.structConst i j k * Δ.derivation k f) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      _ = ∑ i, ∑ j, a i * b j * (Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f)) := by
          refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
          rw [h, Finset.mul_sum]
      _ = _ := by
          simp only [mul_sub, Finset.sum_sub_distrib]
          congr 1
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
  rw [e2, key, e1, e1]
  ring

theorem act_piSingle_one_eq_D (Δ : DerivationDatum M) (i : Fin Δ.rank) (f : M) : Δ.action (Pi.single i 1) f = Δ.derivation i f := by
  simp [DerivationDatum.action, Pi.single_apply]

theorem commutators_of_act_brk (Δ : DerivationDatum M)
    (h : ∀ a b f, Δ.action (Δ.bracket a b) f = Δ.action a (Δ.action b f) - Δ.action b (Δ.action a f))
    (i j : Fin Δ.rank) (f : M) : Δ.derivation i (Δ.derivation j f) - Δ.derivation j (Δ.derivation i f) = ∑ k, Δ.structConst i j k * Δ.derivation k f := by
  have := h (Pi.single i 1) (Pi.single j 1) f
  rw [act_piSingle_one_eq_D, act_piSingle_one_eq_D, act_piSingle_one_eq_D, act_piSingle_one_eq_D] at this
  rw [← this]
  have hb : Δ.bracket (Pi.single i 1) (Pi.single j 1) = fun k => Δ.structConst i j k := by
    funext k
    simp only [DerivationDatum.bracket, act_piSingle_one_eq_D]
    have h1 : ∀ (l : Fin Δ.rank), Δ.derivation l ((Pi.single j (1 : M) : Fin Δ.rank → M) k) = 0 := by
      intro l; rw [Pi.single_apply]; split_ifs <;> simp
    have h2 : ∀ (l : Fin Δ.rank), Δ.derivation l ((Pi.single i (1 : M) : Fin Δ.rank → M) k) = 0 := by
      intro l; rw [Pi.single_apply]; split_ifs <;> simp
    rw [h1, h2]
    simp [Pi.single_apply]
  rw [hb]
  rfl

end Foliation.AllRanks.Resolution

end
