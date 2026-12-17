import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.LiftingUniqueness

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting

open Finset Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

section

variable (p : ℕ) {R : Type*} [CommRing R]

def addPowCorrection (x y : R) : R := ∑ k ∈ Ioo 0 p, x ^ (k - 1) * y ^ (p - k - 1) * ((p.choose k / p : ℕ) : R)

theorem add_pow_prime_eq (hp : p.Prime) (x y : R) : (x + y) ^ p = x ^ p + y ^ p + p * x * y * addPowCorrection p x y :=
  _root_.add_pow_prime_eq hp x y

theorem map_addPowCorrection {R' : Type*} [CommRing R'] (f : R →+* R') (x y : R) : f (addPowCorrection p x y) = addPowCorrection p (f x) (f y) := by
  simp [addPowCorrection, map_sum, map_mul, map_pow, map_natCast]

def addPrimeMulPowCorrection (x u : R) : R := (p : R) ^ (p - 2) * u ^ p + x * u * addPowCorrection p x (p * u)

theorem add_natCast_mul_pow_eq (hp : p.Prime) (x u : R) : (x + p * u) ^ p = x ^ p + (p : R) ^ 2 * addPrimeMulPowCorrection p x u := by
  rw [add_pow_prime_eq p hp, addPrimeMulPowCorrection]
  have h2 : (p : R) ^ p = (p : R) ^ 2 * (p : R) ^ (p - 2) := by
    rw [← pow_add]; congr 1; have := hp.two_le; omega
  rw [mul_pow, h2]; ring

theorem map_addPrimeMulPowCorrection {R' : Type*} [CommRing R'] (f : R →+* R') (x u : R) : f (addPrimeMulPowCorrection p x u) = addPrimeMulPowCorrection p (f x) (f u) := by
  simp [addPrimeMulPowCorrection, map_addPowCorrection, map_natCast]

end

theorem prod_pow_eq_pow_mul_monomial {R : Type*} [CommRing R] {p d : ℕ} (hp : 0 < p) (t : Fin d → R) (γ : Fin d → ℕ) :
    ∏ i, t i ^ γ i = (∏ i, t i ^ (γ i / p)) ^ p * monomial t (fun i => ⟨γ i % p, Nat.mod_lt _ hp⟩) := by
  unfold monomial
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [← pow_mul, ← pow_add]
  congr 1
  exact (Nat.div_add_mod' (γ i) p).symm

theorem map_monomial {R R' : Type*} [CommRing R] [CommRing R'] {p d : ℕ} (f : R →+* R') (t : Fin d → R)
    (α : Fin d → Fin p) : f (monomial t α) = monomial (fun i => f (t i)) α := by
  simp [monomial, map_prod, map_pow]

section

variable {p : ℕ} {S B C : Type*} [CommRing S] [CommRing B] [CommRing C] {d : ℕ}
  (t : Fin d → S) (π : B →+* C) (φ : S →+* C) (b : Fin d → B)

def HasCompatiblePBasisExpansion (p : ℕ) (s : S) (v : B) : Prop :=
  ∃ (c : (Fin d → Fin p) → S) (ch : (Fin d → Fin p) → B) (y : S) (yh : B),
    (∀ α, π (ch α) = φ (c α)) ∧ π yh = φ y ∧
    s = ∑ α, c α ^ p * monomial t α + (p : S) * y ∧ v = ∑ α, ch α ^ p * monomial b α + (p : B) * yh

variable {t π φ b}

theorem map_monomial_eq_of_map_eq (hb : ∀ i, π (b i) = φ (t i)) (α : Fin d → Fin p) :
    π (monomial b α) = φ (monomial t α) := by
  rw [map_monomial, map_monomial]; simp [hb]

theorem map_eq_of_hasCompatiblePBasisExpansion (hb : ∀ i, π (b i) = φ (t i)) {s : S} {v : B} (h : HasCompatiblePBasisExpansion t π φ b p s v) : π v = φ s := by
  obtain ⟨c, ch, y, yh, hc, hy, rfl, rfl⟩ := h
  simp only [map_add, map_sum, map_mul, map_pow, map_natCast, hc, hy, map_monomial_eq_of_map_eq hb]

theorem hasCompatiblePBasisExpansion_zero (hp : 0 < p) : HasCompatiblePBasisExpansion t π φ b p (0 : S) (0 : B) :=
  ⟨0, 0, 0, 0, fun _ => by simp, by simp, by simp [zero_pow hp.ne'], by simp [zero_pow hp.ne']⟩

theorem hasCompatiblePBasisExpansion_add_natCast_mul {s : S} {v : B} (h : HasCompatiblePBasisExpansion t π φ b p s v) {y : S} {yh : B} (hy : π yh = φ y) :
    HasCompatiblePBasisExpansion t π φ b p (s + p * y) (v + p * yh) := by
  obtain ⟨c, ch, y', yh', hc, hy', rfl, rfl⟩ := h
  exact ⟨c, ch, y' + y, yh' + yh, hc, by simp [hy, hy'], by ring, by ring⟩

theorem hasCompatiblePBasisExpansion_add (hp : p.Prime) (hb : ∀ i, π (b i) = φ (t i)) {s s' : S} {v v' : B}
    (h : HasCompatiblePBasisExpansion t π φ b p s v) (h' : HasCompatiblePBasisExpansion t π φ b p s' v') : HasCompatiblePBasisExpansion t π φ b p (s + s') (v + v') := by
  obtain ⟨c, ch, y, yh, hc, hy, rfl, rfl⟩ := h
  obtain ⟨c', ch', y', yh', hc', hy', rfl, rfl⟩ := h'
  refine ⟨c + c', ch + ch', y + y' - ∑ α, c α * c' α * addPowCorrection p (c α) (c' α) * monomial t α,
    yh + yh' - ∑ α, ch α * ch' α * addPowCorrection p (ch α) (ch' α) * monomial b α, fun α => by simp [hc, hc'], ?_, ?_, ?_⟩
  · simp only [map_sub, map_add, map_sum, map_mul, map_addPowCorrection, hc, hc', hy, hy', map_monomial_eq_of_map_eq hb]
  · have key : ∑ α, (c + c') α ^ p * monomial t α = ∑ α, c α ^ p * monomial t α + ∑ α, c' α ^ p * monomial t α
        + (p : S) * ∑ α, c α * c' α * addPowCorrection p (c α) (c' α) * monomial t α := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun α _ => by rw [Pi.add_apply, add_pow_prime_eq p hp]; ring)
    rw [key]; ring
  · have key : ∑ α, (ch + ch') α ^ p * monomial b α = ∑ α, ch α ^ p * monomial b α + ∑ α, ch' α ^ p * monomial b α
        + (p : B) * ∑ α, ch α * ch' α * addPowCorrection p (ch α) (ch' α) * monomial b α := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun α _ => by rw [Pi.add_apply, add_pow_prime_eq p hp]; ring)
    rw [key]; ring

theorem hasCompatiblePBasisExpansion_pow_mul_prod (hp : 0 < p) (hb : ∀ i, π (b i) = φ (t i)) {x : S} {xh : B} (hx : π xh = φ x)
    (γ : Fin d → ℕ) : HasCompatiblePBasisExpansion t π φ b p (x ^ p * ∏ i, t i ^ γ i) (xh ^ p * ∏ i, b i ^ γ i) := by
  classical
  let γ0 : Fin d → Fin p := fun i => ⟨γ i % p, Nat.mod_lt _ hp⟩
  refine ⟨fun α => if α = γ0 then x * ∏ i, t i ^ (γ i / p) else 0,
    fun α => if α = γ0 then xh * ∏ i, b i ^ (γ i / p) else 0, 0, 0, fun α => ?_, by simp, ?_, ?_⟩
  · dsimp only; split_ifs <;> simp [map_prod, hx, hb]
  · rw [prod_pow_eq_pow_mul_monomial hp t γ]
    simp only [ite_pow, zero_pow hp.ne', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring
  · rw [prod_pow_eq_pow_mul_monomial hp b γ]
    simp only [ite_pow, zero_pow hp.ne', ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    ring

theorem hasCompatiblePBasisExpansion_sum (hp : p.Prime) (hb : ∀ i, π (b i) = φ (t i)) {ι : Type*} (F : Finset ι) (x : ι → S)
    (xh : ι → B) (hx : ∀ j, π (xh j) = φ (x j)) (γ : ι → Fin d → ℕ) :
    HasCompatiblePBasisExpansion t π φ b p (∑ j ∈ F, x j ^ p * ∏ i, t i ^ γ j i) (∑ j ∈ F, xh j ^ p * ∏ i, b i ^ γ j i) := by
  have := Finset.sum_induction (s := F) (fun j => ((x j ^ p * ∏ i, t i ^ γ j i, xh j ^ p * ∏ i, b i ^ γ j i) : S × B))
    (fun z => HasCompatiblePBasisExpansion t π φ b p z.1 z.2) (fun _ _ h1 h2 => hasCompatiblePBasisExpansion_add hp hb h1 h2) (hasCompatiblePBasisExpansion_zero hp.pos)
    (fun j _ => hasCompatiblePBasisExpansion_pow_mul_prod hp.pos hb (hx j) (γ j))
  simpa [Prod.fst_sum, Prod.snd_sum] using this

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting
