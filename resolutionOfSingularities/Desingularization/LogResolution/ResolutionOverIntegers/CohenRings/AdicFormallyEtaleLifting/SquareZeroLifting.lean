import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.CompatiblePBasisExpansion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting

open Finset Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NilpotentLifting

theorem sum_pow_mul_monomial_mul_sum {R : Type*} [CommRing R] {p d : ℕ} (t : Fin d → R) (c c' : (Fin d → Fin p) → R) :
    (∑ α, c α ^ p * monomial t α) * (∑ α, c' α ^ p * monomial t α) =
      ∑ q ∈ (univ : Finset (Fin d → Fin p)) ×ˢ (univ : Finset (Fin d → Fin p)),
        (c q.1 * c' q.2) ^ p * ∏ i, t i ^ ((q.1 i : ℕ) + q.2 i) := by
  rw [Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  simp only [monomial, pow_add, Finset.prod_mul_distrib]
  ring

section

variable {p : ℕ} {S B C : Type*} [CommRing S] [CommRing B] [CommRing C] {d : ℕ}
  {t : Fin d → S} {π : B →+* C} {φ : S →+* C} {b : Fin d → B}

theorem hasCompatiblePBasisExpansion_mul (hp : p.Prime) (hb : ∀ i, π (b i) = φ (t i)) {s s' : S} {v v' : B}
    (h : HasCompatiblePBasisExpansion t π φ b p s v) (h' : HasCompatiblePBasisExpansion t π φ b p s' v') : HasCompatiblePBasisExpansion t π φ b p (s * s') (v * v') := by
  obtain ⟨c, ch, y, yh, hc, hy, rfl, rfl⟩ := h
  obtain ⟨c', ch', y', yh', hc', hy', rfl, rfl⟩ := h'
  have hA : π (∑ α, ch α ^ p * monomial b α) = φ (∑ α, c α ^ p * monomial t α) := by
    simp only [map_sum, map_mul, map_pow, hc, map_monomial_eq_of_map_eq hb]
  have hA' : π (∑ α, ch' α ^ p * monomial b α) = φ (∑ α, c' α ^ p * monomial t α) := by
    simp only [map_sum, map_mul, map_pow, hc', map_monomial_eq_of_map_eq hb]
  have hR := hasCompatiblePBasisExpansion_add_natCast_mul (hasCompatiblePBasisExpansion_sum hp hb (univ ×ˢ univ) (fun q => c q.1 * c' q.2) (fun q => ch q.1 * ch' q.2)
    (fun q => by simp [hc, hc']) (fun q i => (q.1 i : ℕ) + q.2 i))
    (y := y * (∑ α, c' α ^ p * monomial t α) + y' * (∑ α, c α ^ p * monomial t α) + p * y * y')
    (yh := yh * (∑ α, ch' α ^ p * monomial b α) + yh' * (∑ α, ch α ^ p * monomial b α) + p * yh * yh')
    (by simp only [map_add, map_mul, map_natCast, hA, hA', hy, hy'])
  rw [← sum_pow_mul_monomial_mul_sum, ← sum_pow_mul_monomial_mul_sum] at hR
  convert hR using 1 <;> ring

variable (hp : p.Prime) (hb : ∀ i, π (b i) = φ (t i))
  (hM : ∀ m ∈ RingHom.ker π, ∀ m' ∈ RingHom.ker π, m * m' = 0)
  (hpM : ∀ m ∈ RingHom.ker π, (p : B) * m = 0)
include hp hb hM hpM

omit hb hM in
theorem natCast_mul_eq_of_map_eq {x x' : B} (h : π x = π x') : (p : B) * x = p * x' := by
  have := hpM (x - x') (by simp [RingHom.mem_ker, h])
  linear_combination this

omit hb in
theorem pow_eq_of_map_eq {x x' : B} (h : π x = π x') : x ^ p = x' ^ p := by
  have hm : x - x' ∈ RingHom.ker π := by simp [RingHom.mem_ker, h]
  have h1 := hM _ hm _ hm
  have h2 := hpM _ hm
  have e := add_pow_prime_eq p hp x' (x - x')
  rw [show x' + (x - x') = x by ring] at e
  have hz : (x - x') ^ p = 0 := by
    obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by have := hp.two_le; omega⟩
    rw [hk, pow_add, sq, h1, mul_zero]
  linear_combination e + hz + x' * addPowCorrection p x' (x - x') * h2

theorem eq_of_hasCompatiblePBasisExpansion (hπ : Function.Surjective π) (hS : IsSMulRegular S (p : S))
    (hP : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i)))
    {s : S} {v v' : B} (h : HasCompatiblePBasisExpansion t π φ b p s v) (h' : HasCompatiblePBasisExpansion t π φ b p s v') : v = v' := by
  obtain ⟨c, ch, y, yh, hc, hy, hs, rfl⟩ := h
  obtain ⟨c', ch', y', yh', hc', hy', hs', rfl⟩ := h'
  set I := Ideal.span {(p : S)}
  have hp0 : ((p : ℕ) : S ⧸ I) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I), Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have hmk : ∀ (e : (Fin d → Fin p) → S) (z : S), s = ∑ α, e α ^ p * monomial t α + (p : S) * z →
      Ideal.Quotient.mk I s = ∑ α, (Ideal.Quotient.mk I (e α)) ^ p *
        monomial (fun i => Ideal.Quotient.mk I (t i)) α := by
    intro e z hz
    rw [hz]; simp only [map_add, map_sum, map_mul, map_pow, map_monomial, map_natCast, hp0, zero_mul, add_zero]
  obtain ⟨e0, -, huniq⟩ := hP (Ideal.Quotient.mk I s)
  have hcc : ∀ α, Ideal.Quotient.mk I (c α) = Ideal.Quotient.mk I (c' α) := fun α =>
    congrFun ((huniq _ (hmk c y hs)).trans (huniq _ (hmk c' y' hs')).symm) α
  have hu : ∀ α, ∃ u, c' α = c α + p * u := fun α => by
    have := Ideal.Quotient.eq.mp (hcc α).symm
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp this
    exact ⟨u, by linear_combination -hu⟩
  choose u hu using hu
  choose uh huh using fun α => hπ (φ (u α))
  have eS : ∑ α, c' α ^ p * monomial t α = ∑ α, c α ^ p * monomial t α
      + (p : S) ^ 2 * ∑ α, addPrimeMulPowCorrection p (c α) (u α) * monomial t α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun α _ => by rw [hu α, add_natCast_mul_pow_eq p hp]; ring)
  have e3 : (p : S) * y = (p : S) * (y' + p * ∑ α, addPrimeMulPowCorrection p (c α) (u α) * monomial t α) := by
    linear_combination (hs.symm.trans hs') + eS
  have e4 : y = y' + p * ∑ α, addPrimeMulPowCorrection p (c α) (u α) * monomial t α := hS (by simp only [smul_eq_mul]; exact e3)
  have eB : ∑ α, ch' α ^ p * monomial b α = ∑ α, ch α ^ p * monomial b α
      + (p : B) ^ 2 * ∑ α, addPrimeMulPowCorrection p (ch α) (uh α) * monomial b α := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun α _ => ?_)
    have hl : π (ch' α) = π (ch α + p * uh α) := by
      rw [hc', hu α]; simp [hc, huh]
    rw [pow_eq_of_map_eq hp hM hpM hl, add_natCast_mul_pow_eq p hp]; ring
  have hpy : (p : B) * yh = (p : B) * (yh' + p * ∑ α, addPrimeMulPowCorrection p (ch α) (uh α) * monomial b α) := by
    apply natCast_mul_eq_of_map_eq hp hpM
    rw [hy, e4]
    simp only [map_add, map_mul, map_natCast, map_sum, map_addPrimeMulPowCorrection, hc, huh, hy', map_monomial_eq_of_map_eq hb]
  linear_combination -eB + hpy

theorem exists_hasCompatiblePBasisExpansion (hπ : Function.Surjective π)
    (hP : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) (s : S) :
    ∃ v, HasCompatiblePBasisExpansion t π φ b p s v := by
  obtain ⟨c, y, hs⟩ := isPBasisSpanningModPrime_of_isPBasis hP s
  choose ch hch using fun α => hπ (φ (c α))
  obtain ⟨yh, hyh⟩ := hπ (φ y)
  exact ⟨_, c, ch, y, yh, hch, hyh, hs, rfl⟩

theorem exists_lift_of_ker_sq_eq_zero (hπ : Function.Surjective π) (hS : IsSMulRegular S (p : S))
    (hP : IsPBasis p (fun i => Ideal.Quotient.mk (Ideal.span {(p : S)}) (t i))) :
    ∃ f : S →+* B, π.comp f = φ ∧ ∀ i, f (t i) = b i := by
  choose σ hσ using exists_hasCompatiblePBasisExpansion hp hb hM hpM hπ hP
  have U : ∀ {s : S} {v v' : B}, HasCompatiblePBasisExpansion t π φ b p s v → HasCompatiblePBasisExpansion t π φ b p s v' → v = v' :=
    fun h h' => eq_of_hasCompatiblePBasisExpansion hp hb hM hpM hπ hS hP h h'
  have h1 : HasCompatiblePBasisExpansion t π φ b p (1 : S) (1 : B) := by
    simpa using hasCompatiblePBasisExpansion_pow_mul_prod (t := t) (b := b) hp.pos hb (x := 1) (xh := 1) (by simp) 0
  have ht : ∀ i, HasCompatiblePBasisExpansion t π φ b p (t i) (b i) := fun i => by
    simpa [Pi.single_apply, pow_ite] using
      hasCompatiblePBasisExpansion_pow_mul_prod (t := t) (b := b) hp.pos hb (x := 1) (xh := 1) (by simp) (Pi.single i 1)
  refine ⟨{ toFun := σ, map_one' := U (hσ 1) h1,
            map_mul' := fun x y => U (hσ (x * y)) (hasCompatiblePBasisExpansion_mul hp hb (hσ x) (hσ y)),
            map_zero' := U (hσ 0) (hasCompatiblePBasisExpansion_zero hp.pos),
            map_add' := fun x y => U (hσ (x + y)) (hasCompatiblePBasisExpansion_add hp hb (hσ x) (hσ y)) }, ?_, ?_⟩
  · exact RingHom.ext fun s => map_eq_of_hasCompatiblePBasisExpansion hb (hσ s)
  · intro i; exact U (hσ (t i)) (ht i)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting
