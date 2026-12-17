import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.FrobeniusTaylorLift

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {d : ℕ} {R : Type*} [CommRing R] [CharP R p]
  {t : Fin d → R}

section
variable {C B : Type*} [CommRing C] [CommRing B]

noncomputable def lift (ht : IsPBasis R p t) (F : B →+* C) (ψ : R →+* B) (ts : Fin d → C)
    (hFt : ∀ i, F (ψ (t i)) = ts i ^ p) : R →+* C where
  toFun := liftToFun ht F ψ ts
  map_one' := by
    have h := liftToFun_sum_pow_mul_monomial ht F ψ ts hFt (ι := Unit) (fun _ => 1) (fun _ => 0)
    simpa [monomial_zero] using h
  map_zero' := by
    have h := liftToFun_sum_pow_mul_monomial ht F ψ ts hFt (ι := Empty) (fun _ => 1) (fun _ => 0)
    simpa using h
  map_mul' r s := by
    have e : r * s = ∑ x : (Fin d → Fin p) × (Fin d → Fin p),
        (coeff ht r x.1 * coeff ht s x.2) ^ p * monomial t (toExponents x.1 + toExponents x.2) := by
      calc r * s = (∑ α, coeff ht r α ^ p * monomial t (toExponents α)) *
            (∑ β, coeff ht s β ^ p * monomial t (toExponents β)) := by rw [← eq_sum_coeff_pow_mul_monomial ht r, ← eq_sum_coeff_pow_mul_monomial ht s]
        _ = _ := by
          rw [sum_mul_sum, Fintype.sum_prod_type]
          refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
          rw [monomial_add, mul_pow]; ring
    rw [e, liftToFun_sum_pow_mul_monomial ht F ψ ts hFt]
    unfold liftToFun
    rw [sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
    rw [map_mul, map_mul, monomial_add]; ring
  map_add' r s := by
    have e : r + s = ∑ x : (Fin d → Fin p) ⊕ (Fin d → Fin p),
        (Sum.elim (coeff ht r) (coeff ht s) x) ^ p * monomial t (Sum.elim toExponents toExponents x) := by
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← eq_sum_coeff_pow_mul_monomial ht r, ← eq_sum_coeff_pow_mul_monomial ht s]
    rw [e, liftToFun_sum_pow_mul_monomial ht F ψ ts hFt, Fintype.sum_sum_type]
    rfl

theorem lift_apply_pBasis (ht : IsPBasis R p t) (F : B →+* C) (ψ : R →+* B) (ts : Fin d → C)
    (hFt : ∀ i, F (ψ (t i)) = ts i ^ p) (i : Fin d) : lift ht F ψ ts hFt (t i) = ts i := by
  have e : t i = ∑ _j : Unit, (1 : R) ^ p * monomial t (Pi.single i 1) := by simp [monomial_single]
  change liftToFun ht F ψ ts (t i) = ts i
  rw [e, liftToFun_sum_pow_mul_monomial ht F ψ ts hFt]
  simp [monomial_single]

theorem comp_lift (ht : IsPBasis R p t) (π : C →+* B) (F : B →+* C) (ψ : R →+* B)
    (ts : Fin d → C) (hFt : ∀ i, F (ψ (t i)) = ts i ^ p) (hπF : ∀ b, π (F b) = b ^ p)
    (hts : ∀ i, π (ts i) = ψ (t i)) : π.comp (lift ht F ψ ts hFt) = ψ := by
  ext r
  change π (liftToFun ht F ψ ts r) = ψ r
  conv_rhs => rw [eq_sum_coeff_pow_mul_monomial ht r]
  unfold liftToFun
  rw [map_sum, map_sum]
  refine sum_congr rfl fun α _ => ?_
  rw [map_mul, map_mul, map_pow, hπF, map_monomial, map_monomial]
  simp_rw [hts]

end

section
variable {C B : Type*} [CommRing C] [CommRing B]

theorem exists_lift_of_forall_ker_pow_eq_zero [CharP C p] (ht : IsPBasis R p t) (π : C →+* B)
    (hπ : Function.Surjective π) (hN : ∀ x, π x = 0 → x ^ p = 0) (ψ : R →+* B) (ts : Fin d → C)
    (hts : ∀ i, π (ts i) = ψ (t i)) : ∃ φ : R →+* C, π.comp φ = ψ ∧ ∀ i, φ (t i) = ts i := by
  have hFt : ∀ i, frobeniusLift π hπ hN (ψ (t i)) = ts i ^ p := fun i => by rw [← hts, frobeniusLift_apply]
  have hπF : ∀ b, π (frobeniusLift π hπ hN b) = b ^ p := fun b => by
    obtain ⟨x, rfl⟩ := hπ b; rw [frobeniusLift_apply, map_pow]
  exact ⟨lift ht _ ψ ts hFt, comp_lift ht π _ ψ ts hFt hπF hts, lift_apply_pBasis ht _ ψ ts hFt⟩

theorem ringHom_ext_of_isNilpotent_ker [CharP C p]
    (hspan : ∀ r : R, ∃ c : (Fin d → Fin p) → R, r = ∑ α, c α ^ p * monomial t (toExponents α))
    (π : C →+* B) (hnil : IsNilpotent (RingHom.ker π)) (φ₁ φ₂ : R →+* C)
    (h : π.comp φ₁ = π.comp φ₂) (h1 : ∀ i, φ₁ (t i) = φ₂ (t i)) : φ₁ = φ₂ := by
  have key : ∀ k r, φ₁ r - φ₂ r ∈ RingHom.ker π ^ (p ^ k) := by
    intro k
    induction k with
    | zero =>
      intro r
      rw [pow_zero, pow_one, RingHom.mem_ker, map_sub, sub_eq_zero]
      simpa using RingHom.congr_fun h r
    | succ k ih =>
      intro r
      obtain ⟨c, hc⟩ := hspan r
      have e : φ₁ r - φ₂ r =
          ∑ α, (φ₁ (c α) - φ₂ (c α)) ^ p * monomial (fun i => φ₁ (t i)) (toExponents α) := by
        conv_lhs => rw [hc]
        rw [map_sum, map_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun α _ => ?_
        rw [map_mul, map_mul, map_pow, map_pow, map_monomial, map_monomial, sub_pow_char]
        simp_rw [h1]; ring
      rw [e]
      refine Ideal.sum_mem _ fun α _ => Ideal.mul_mem_right _ _ ?_
      rw [pow_succ, pow_mul]
      exact Ideal.pow_mem_pow (ih _) p
  obtain ⟨n, hn⟩ := hnil
  ext r
  have hle : RingHom.ker π ^ (p ^ n) ≤ RingHom.ker π ^ n :=
    Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le
  have := hle (key n r)
  rw [hn, Ideal.zero_eq_bot, Ideal.mem_bot, sub_eq_zero] at this
  exact this

theorem charP_quotient [CharP C p] (I : Ideal C) (hI : I ≠ ⊤) : CharP (C ⧸ I) p := by
  have : Nontrivial (C ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (Ideal.Quotient.mk I),
    CharP.cast_eq_zero, map_zero]

end

section
universe u

theorem exists_lift_of_ker_pow_eq_bot (ht : IsPBasis R p t) (k : ℕ) : ∀ {C B : Type u} [CommRing C] [CommRing B]
    [CharP C p] (π : C →+* B), Function.Surjective π → RingHom.ker π ^ (p ^ k) = ⊥ →
    ∀ (ψ : R →+* B) (ts : Fin d → C), (∀ i, π (ts i) = ψ (t i)) →
      ∃ φ : R →+* C, π.comp φ = ψ ∧ ∀ i, φ (t i) = ts i := by
  induction k with
  | zero =>
    intro C B _ _ _ π hπ hk ψ ts hts
    refine exists_lift_of_forall_ker_pow_eq_zero ht π hπ (fun x hx => ?_) ψ ts hts
    have hx' : x ∈ RingHom.ker π ^ (p ^ 0) := by simpa using hx
    rw [hk, Ideal.mem_bot] at hx'
    rw [hx', zero_pow hp.out.ne_zero]
  | succ k ih =>
    intro C B _ _ _ π hπ hk ψ ts hts
    have hI : RingHom.ker π ^ p ≠ ⊤ := by
      intro htop
      have h1 : (1 : C) ∈ RingHom.ker π ^ (p ^ (k + 1)) := by
        rw [pow_succ', pow_mul]
        simpa using Ideal.pow_mem_pow (show (1 : C) ∈ RingHom.ker π ^ p from htop ▸ Submodule.mem_top) (p ^ k)
      rw [hk, Ideal.mem_bot] at h1
      have : Nontrivial C := CharP.nontrivial_of_char_ne_one hp.out.ne_one
      exact one_ne_zero h1
    have := charP_quotient (p := p) (RingHom.ker π ^ p) hI
    let π' : C ⧸ RingHom.ker π ^ p →+* B :=
      Ideal.Quotient.lift _ π (fun a ha => Ideal.pow_le_self hp.out.ne_zero ha)
    have hπ'mk : ∀ x, π' (Ideal.Quotient.mk _ x) = π x := fun x => Ideal.Quotient.lift_mk _ _ _
    have hπ' : Function.Surjective π' := fun b => by
      obtain ⟨x, hx⟩ := hπ b; exact ⟨Ideal.Quotient.mk _ x, by rw [hπ'mk, hx]⟩
    have hN' : ∀ x, π' x = 0 → x ^ p = 0 := by
      intro x hx
      obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [hπ'mk] at hx
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.pow_mem_pow hx p
    obtain ⟨ψ', hψ', ht'⟩ := exists_lift_of_forall_ker_pow_eq_zero ht π' hπ' hN' ψ (fun i => Ideal.Quotient.mk _ (ts i))
      (fun i => by rw [hπ'mk, hts])
    have hk' : RingHom.ker (Ideal.Quotient.mk (RingHom.ker π ^ p)) ^ (p ^ k) = ⊥ := by
      rw [Ideal.mk_ker, ← pow_mul, ← pow_succ']; exact hk
    obtain ⟨φ, hφ, hφt⟩ := ih (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective hk' ψ' ts
      (fun i => (ht' i).symm)
    refine ⟨φ, ?_, hφt⟩
    have e : π = π'.comp (Ideal.Quotient.mk _) := by ext x; exact (hπ'mk x).symm
    rw [e, RingHom.comp_assoc, hφ, hψ']

theorem hasUniqueNilpotentLifting (ht : IsPBasis R p t) : HasUniqueNilpotentLifting.{u} R p t := by
  intro C B _ _ _ π hπ hnil ψ ts hts
  obtain ⟨n, hn⟩ := hnil
  have hk : RingHom.ker π ^ (p ^ n) = ⊥ := by
    rw [Ideal.zero_eq_bot] at hn
    exact le_bot_iff.1 ((Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le).trans hn.le)
  obtain ⟨φ, h1, h2⟩ := exists_lift_of_ker_pow_eq_bot ht n π hπ hk ψ ts hts
  refine ⟨φ, ⟨h1, h2⟩, fun φ' h' => ?_⟩
  exact ringHom_ext_of_isNilpotent_ker (fun r => (ht r).exists) π ⟨n, hn⟩ φ' φ (h'.1.trans h1.symm)
    (fun i => (h'.2 i).trans (h2 i).symm)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisUniqueLifting
