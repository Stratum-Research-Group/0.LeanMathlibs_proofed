import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.UniqueAdicLifting

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting

open Finset

section
variable {R S : Type*} [CommRing R] [CommRing S] {d : ℕ}

theorem monomial_add (t : Fin d → R) (γ δ : Fin d → ℕ) : monomial t (γ + δ) = monomial t γ * monomial t δ := by
  simp [monomial, pow_add, prod_mul_distrib]

theorem monomial_zero (t : Fin d → R) : monomial t 0 = 1 := by simp [monomial]

theorem map_monomial (f : R →+* S) (t : Fin d → R) (γ : Fin d → ℕ) :
    f (monomial t γ) = monomial (fun i => f (t i)) γ := by
  simp [monomial, map_prod, map_pow]

theorem monomial_single (t : Fin d → R) (i : Fin d) : monomial t (Pi.single i 1) = t i := by
  unfold monomial
  rw [prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem monomial_pow (t : Fin d → R) (p : ℕ) (q : Fin d → ℕ) :
    monomial (fun i => t i ^ p) q = monomial t q ^ p := by
  simp only [monomial, ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_mul, mul_comm]

theorem monomial_eq_monomial_div_pow_mul_monomial_mod (t : Fin d → R) (p : ℕ) (γ : Fin d → ℕ) :
    monomial t γ = monomial t (fun i => γ i / p) ^ p * monomial t (fun i => γ i % p) := by
  rw [← monomial_pow, monomial, monomial, monomial, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [← pow_mul, ← pow_add, Nat.div_add_mod]

end

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ}

def exponentsMod (γ : Fin d → ℕ) : Fin d → Fin p := fun i => ⟨γ i % p, Nat.mod_lt _ hp.out.pos⟩

theorem toExponents_exponentsMod (γ : Fin d → ℕ) : toExponents (exponentsMod (p := p) γ) = fun i => γ i % p := rfl

variable {R : Type*} [CommRing R] [CharP R p]

theorem sum_pow_mul_monomial_eq_sum_toExponents {ι : Type*} [Fintype ι] (t : Fin d → R) (a : ι → R) (γ : ι → Fin d → ℕ) :
    ∑ j, a j ^ p * monomial t (γ j) =
      ∑ α : Fin d → Fin p, (∑ j ∈ univ.filter (fun j => exponentsMod (γ j) = α),
        a j * monomial t (fun i => γ j i / p)) ^ p * monomial t (toExponents α) := by
  have h1 : ∀ j, a j ^ p * monomial t (γ j) =
      (a j * monomial t (fun i => γ j i / p)) ^ p * monomial t (toExponents (exponentsMod (p := p) (γ j))) := by
    intro j; rw [monomial_eq_monomial_div_pow_mul_monomial_mod t p (γ j), toExponents_exponentsMod, mul_pow, mul_assoc]
  simp_rw [h1]
  rw [← sum_fiberwise univ (fun j => exponentsMod (p := p) (γ j))]
  refine sum_congr rfl fun α _ => ?_
  rw [sum_pow_char, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [(mem_filter.1 hj).2]

section
variable {C B : Type*} [CommRing C] [CommRing B]

noncomputable def frobeniusLift [CharP C p] (π : C →+* B) (hπ : Function.Surjective π)
    (hN : ∀ x, π x = 0 → x ^ p = 0) : B →+* C :=
  (π.liftOfSurjective hπ) ⟨frobenius C p, fun x hx => by
    rw [RingHom.mem_ker] at hx ⊢; rw [frobenius_def]; exact hN x hx⟩

theorem frobeniusLift_apply [CharP C p] (π : C →+* B) (hπ : Function.Surjective π)
    (hN : ∀ x, π x = 0 → x ^ p = 0) (x : C) : frobeniusLift π hπ hN (π x) = x ^ p := by
  unfold frobeniusLift; rw [RingHom.liftOfSurjective_comp_apply]; exact frobenius_def p x

variable {t : Fin d → R}

noncomputable def coeff (ht : IsPBasis R p t) (r : R) : (Fin d → Fin p) → R := (ht r).exists.choose

theorem eq_sum_coeff_pow_mul_monomial (ht : IsPBasis R p t) (r : R) : r = ∑ α, coeff ht r α ^ p * monomial t (toExponents α) :=
  (ht r).exists.choose_spec

theorem eq_coeff_of_eq_sum_pow_mul_monomial (ht : IsPBasis R p t) (r : R) (c : (Fin d → Fin p) → R)
    (h : r = ∑ α, c α ^ p * monomial t (toExponents α)) : c = coeff ht r :=
  (ht r).unique h (eq_sum_coeff_pow_mul_monomial ht r)

noncomputable def liftToFun (ht : IsPBasis R p t) (F : B →+* C) (ψ : R →+* B) (ts : Fin d → C)
    (r : R) : C :=
  ∑ α, F (ψ (coeff ht r α)) * monomial ts (toExponents α)

theorem map_comp_monomial_eq_monomial_pow (F : B →+* C) (ψ : R →+* B) (ts : Fin d → C)
    (hFt : ∀ i, F (ψ (t i)) = ts i ^ p) (q : Fin d → ℕ) : F (ψ (monomial t q)) = monomial ts q ^ p := by
  rw [map_monomial, map_monomial]; simp_rw [hFt]; exact monomial_pow ts p q

theorem liftToFun_sum_pow_mul_monomial (ht : IsPBasis R p t) (F : B →+* C) (ψ : R →+* B) (ts : Fin d → C)
    (hFt : ∀ i, F (ψ (t i)) = ts i ^ p) {ι : Type*} [Fintype ι] (a : ι → R)
    (γ : ι → Fin d → ℕ) :
    liftToFun ht F ψ ts (∑ j, a j ^ p * monomial t (γ j)) = ∑ j, F (ψ (a j)) * monomial ts (γ j) := by
  have hc := eq_coeff_of_eq_sum_pow_mul_monomial ht _ _ (sum_pow_mul_monomial_eq_sum_toExponents t a γ)
  unfold liftToFun
  rw [← hc]
  conv_rhs => rw [← sum_fiberwise univ (fun j => exponentsMod (p := p) (γ j))]
  refine sum_congr rfl fun α _ => ?_
  rw [map_sum, map_sum, sum_mul]
  refine sum_congr rfl fun j hj => ?_
  rw [map_mul, map_mul, map_comp_monomial_eq_monomial_pow F ψ ts hFt, monomial_eq_monomial_div_pow_mul_monomial_mod ts p (γ j), ← (mem_filter.1 hj).2, toExponents_exponentsMod,
    mul_assoc]

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting
