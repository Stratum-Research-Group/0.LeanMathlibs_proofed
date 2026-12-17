import Desingularization.MathlibCompat.PolynomialCoefficients
import Foliation.Algebra.WeakIzumiStatement
import Foliation.Algebra.WeakIzumiCounting

namespace Foliation.Algebra

open IsLocalRing Module WithZero

section valIdeal

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K]

def valuationLevelIdeal (v : Valuation K (WithZero (Multiplicative ℤ)))
    (h1 : ∀ r : R, v (algebraMap R K r) ≤ 1) (j : ℕ) : Ideal R where
  carrier := {r | v (algebraMap R K r) ≤ exp (-(j : ℤ))}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, map_add] at *
    exact (v.map_add _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, map_mul] at *
    calc v (algebraMap R K c) * v (algebraMap R K x) ≤ 1 * exp (-(j : ℤ)) := mul_le_mul' (h1 c) hx
      _ = _ := one_mul _

variable (v : Valuation K (WithZero (Multiplicative ℤ))) (h1 : ∀ r : R, v (algebraMap R K r) ≤ 1)

lemma mem_valuationLevelIdeal {j : ℕ} {r : R} :
    r ∈ valuationLevelIdeal v h1 j ↔ v (algebraMap R K r) ≤ exp (-(j : ℤ)) := Iff.rfl

lemma valuationLevelIdeal_antitone : Antitone (valuationLevelIdeal v h1) := fun i j hij r hr =>
  hr.trans (exp_le_exp.2 (by omega))

lemma valuationLevelIdeal_mul_le (i j : ℕ) : valuationLevelIdeal v h1 i * valuationLevelIdeal v h1 j ≤ valuationLevelIdeal v h1 (i + j) :=
  Ideal.mul_le.2 fun r hr s hs => by
    rw [mem_valuationLevelIdeal, map_mul, map_mul]
    calc _ ≤ exp (-(i : ℤ)) * exp (-(j : ℤ)) := mul_le_mul' hr hs
      _ = exp (-((i + j : ℕ) : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring

lemma withZeroMulInt_le_exp_neg_one_of_lt_one {x : WithZero (Multiplicative ℤ)} (hx : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact _root_.zero_le
  · obtain ⟨c, rfl⟩ : ∃ c, x = exp c := ⟨log x, (exp_log h0).symm⟩
    rw [← exp_zero, exp_lt_exp] at hx
    exact exp_le_exp.2 (by omega)

lemma maximalIdeal_le_valuationLevelIdeal_one [IsLocalRing R]
    (hm : ∀ r ∈ maximalIdeal R, v (algebraMap R K r) < 1) : maximalIdeal R ≤ valuationLevelIdeal v h1 1 :=
  fun r hr => by
    rw [mem_valuationLevelIdeal]
    simpa using withZeroMulInt_le_exp_neg_one_of_lt_one (hm r hr)

lemma valuationLevelIdeal_one_le_maximalIdeal [IsLocalRing R] : valuationLevelIdeal v h1 1 ≤ maximalIdeal R := by
  intro r hr
  rw [mem_valuationLevelIdeal] at hr
  rw [mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  obtain ⟨s, hs⟩ := hu.exists_right_inv
  have h2 : v (algebraMap R K r) * v (algebraMap R K s) = 1 := by
    rw [← map_mul, ← map_mul, hs, map_one, map_one]
  have h3 : v (algebraMap R K r) < 1 :=
    hr.trans_lt (by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num))
  exact (mul_lt_one_of_lt_of_le h3 (h1 s)).ne h2

end valIdeal

lemma valuation_eq_one_of_isUnit_valuationSubring {K : Type*} [Field K] (v : Valuation K (WithZero (Multiplicative ℤ)))
    {z : v.valuationSubring} (hz : IsUnit z) : v (z : K) = 1 := by
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  have hk : (z : K) * (w : K) = 1 := congrArg Subtype.val hw
  have h2 : v (z : K) * v (w : K) = 1 := by rw [← map_mul, hk, map_one]
  rcases (show v (z : K) ≤ 1 from z.2).lt_or_eq with h | h
  · exact absurd h2 (mul_lt_one_of_lt_of_le h (show v (w : K) ≤ 1 from w.2)).ne
  · exact h

universe u

theorem weakIzumiBound_of_regularLocal {R : Type u} [CommRing R] [IsDomain R] [IsRegularLocalRing R]
    (v : Valuation (FractionRing R) (WithZero (Multiplicative ℤ)))
    (h1 : ∀ r : R, v (algebraMap R (FractionRing R) r) ≤ 1)
    (hm : ∀ r ∈ maximalIdeal R, v (algebraMap R (FractionRing R) r) < 1) (n : ℕ)
    (hdim : ringKrullDim R = n)
    (htr : letI := (residueFieldMapToValuation v h1 hm).toAlgebra
      Algebra.trdeg (ResidueField R) (ResidueField v.valuationSubring) = ((n - 1 : ℕ) : Cardinal)) :
    ∃ q : ℕ, ∀ f : R, v (algebraMap R (FractionRing R) f) ≤ WithZero.exp (-(q : ℤ)) →
      f ∈ maximalIdeal R ^ 2 := by
  let _ := (residueFieldMapToValuation v h1 hm).toAlgebra

  by_cases hm0 : maximalIdeal R = ⊥
  · refine ⟨1, fun f hf => ?_⟩
    have hf' := valuationLevelIdeal_one_le_maximalIdeal v h1 (show f ∈ valuationLevelIdeal v h1 1 by
      rw [mem_valuationLevelIdeal]; simpa using hf)
    rw [hm0] at hf' ⊢
    rw [Submodule.mem_bot] at hf'
    rw [hf']
    exact Submodule.zero_mem _
  obtain ⟨s, hsm, hs0⟩ : ∃ s ∈ maximalIdeal R, s ≠ 0 := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  set K := FractionRing R
  set t := n - 1 with ht
  have hemb : finrank (ResidueField R) (CotangentSpace R) ≤ t + 1 := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).1 inferInstance
    rw [hdim] at h
    have h' : finrank (ResidueField R) (CotangentSpace R) = n := by exact_mod_cast h
    omega

  obtain ⟨u, hu⟩ : ∃ u : Fin t → ResidueField v.valuationSubring,
      AlgebraicIndependent (ResidueField R) u := by
    have hinj : Function.Injective
        (algebraMap (ResidueField R) (ResidueField v.valuationSubring)) := RingHom.injective _
    have : FaithfulSMul (ResidueField R) (ResidueField v.valuationSubring) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField v.valuationSubring)
    have hcard : Cardinal.mk S = t := by rw [hS.cardinalMk_eq_trdeg, htr]
    obtain ⟨e⟩ := Cardinal.mk_eq_nat_iff.1 hcard
    exact ⟨fun i => (e.symm i : ResidueField v.valuationSubring), hS.1.comp _ e.symm.injective⟩

  choose wV hwV using fun i => IsLocalRing.residue_surjective (R := v.valuationSubring) (u i)
  have hwunit : ∀ i, IsUnit (wV i) := fun i => by
    by_contra hnu
    have h0 : residue v.valuationSubring (wV i) = 0 := (residue_eq_zero_iff _).2 ((mem_maximalIdeal _).2 hnu)
    exact hu.ne_zero i (by rw [← hwV i, h0])
  have hwv : ∀ i, v (wV i : K) = 1 := fun i => valuation_eq_one_of_isUnit_valuationSubring v (hwunit i)
  choose g h hh hgh using fun i => IsFractionRing.div_surjective (A := R) (wV i : K)
  have hhne : ∀ i, algebraMap R K (h i) ≠ 0 := fun i =>
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (hh i)
  have hg : ∀ i, algebraMap R K (g i) = (wV i : K) * algebraMap R K (h i) := fun i => by
    rw [← hgh i, div_mul_cancel₀ _ (hhne i)]

  set H := s * ∏ i, h i with hH
  have hH0 : algebraMap R K H ≠ 0 := by
    rw [hH, map_mul, map_prod]
    exact mul_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hs0)) (Finset.prod_ne_zero_iff.2 fun i _ => hhne i)
  have hHle : v (algebraMap R K H) ≤ exp (-1) := by
    rw [hH, map_mul, map_mul]
    calc _ ≤ exp (-1) * 1 := mul_le_mul' (withZeroMulInt_le_exp_neg_one_of_lt_one (hm s hsm)) (h1 _)
      _ = _ := mul_one _
  obtain ⟨C, hC1, hCv⟩ : ∃ C : ℕ, 1 ≤ C ∧ v (algebraMap R K H) = exp (-(C : ℤ)) := by
    have hv0 : v (algebraMap R K H) ≠ 0 := (Valuation.ne_zero_iff v).2 hH0
    obtain ⟨c, hc⟩ : ∃ c, v (algebraMap R K H) = exp c := ⟨log _, (exp_log hv0).symm⟩
    rw [hc, exp_le_exp] at hHle
    refine ⟨(-c).toNat, by omega, ?_⟩
    rw [hc]; congr 1; omega

  let P : (n' : ℕ) → (Fin t → Fin (n' + 1)) → R := fun n' α =>
    s ^ n' * ∏ i, (g i ^ (α i : ℕ) * h i ^ (n' - α i))
  have hPK : ∀ n' α, algebraMap R K (P n' α) =
      algebraMap R K H ^ n' * ∏ i, (wV i : K) ^ (α i : ℕ) := by
    intro n' α
    simp only [P]
    rw [map_mul, map_pow, map_prod, hH, map_mul, map_prod, mul_pow, ← Finset.prod_pow, mul_assoc,
      ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    have ha : (α i : ℕ) ≤ n' := Nat.lt_succ_iff.1 (α i).2
    rw [map_mul, map_pow, map_pow, hg, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' ha,
      mul_comm]
  have hvP : ∀ n' α, v (algebraMap R K (P n' α)) = exp (-((n' * C : ℕ) : ℤ)) := by
    intro n' α
    rw [hPK, map_mul, map_pow, map_prod, hCv]
    simp only [map_pow, hwv, one_pow, Finset.prod_const_one, mul_one]
    rw [← exp_nsmul]
    congr 1
    push_cast
    ring
  have hP : ∀ n' α, P n' α ∈ valuationLevelIdeal v h1 (n' * C) := fun n' α =>
    (mem_valuationLevelIdeal v h1).2 (hvP n' α).le
  have hres : ∀ r : R, algebraMap (ResidueField R) (ResidueField v.valuationSubring) (residue R r) =
      residue v.valuationSubring (toValuationSubringOfLeOne v h1 r) := fun r => rfl
  have hind : ∀ n' (c : (Fin t → Fin (n' + 1)) → R),
      (∑ α, c α * P n' α) ∈ valuationLevelIdeal v h1 (n' * C + 1) → ∀ α, c α ∈ maximalIdeal R := by
    intro n' c hc α0
    set Z : v.valuationSubring :=
      ∑ α, toValuationSubringOfLeOne v h1 (c α) * ∏ i, wV i ^ (α i : ℕ) with hZ
    have hZK : (Z : K) = ∑ α, algebraMap R K (c α) * ∏ i, (wV i : K) ^ (α i : ℕ) := by
      rw [hZ]
      simp [toValuationSubringOfLeOne]
      rfl
    have hsumK : algebraMap R K (∑ α, c α * P n' α) = algebraMap R K H ^ n' * (Z : K) := by
      rw [hZK, Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, hPK]
      ring
    have hZv : v (Z : K) < 1 := by
      have h0 := (mem_valuationLevelIdeal v h1).1 hc
      rw [hsumK, map_mul, map_pow, hCv] at h0
      have e1 : exp (-(C : ℤ)) ^ n' = exp (-((n' * C : ℕ) : ℤ)) := by
        rw [← exp_nsmul]; congr 1; push_cast; ring
      have e2 : exp (-((n' * C + 1 : ℕ) : ℤ)) = exp (-((n' * C : ℕ) : ℤ)) * exp (-1) := by
        rw [← exp_add]; congr 1; push_cast; ring
      rw [e1, e2] at h0
      have h3 := mul_le_mul' (le_refl (exp (-((n' * C : ℕ) : ℤ)))⁻¹) h0
      rw [inv_mul_cancel_left₀ exp_ne_zero, inv_mul_cancel_left₀ exp_ne_zero] at h3
      exact h3.trans_lt (by rw [← exp_zero]; exact exp_lt_exp.2 (by norm_num))
    have hZres : residue v.valuationSubring Z = 0 := by
      rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff]
      intro hu'
      exact absurd (valuation_eq_one_of_isUnit_valuationSubring v hu') hZv.ne
    let ev : (Fin t → Fin (n' + 1)) → (Fin t →₀ ℕ) := fun α =>
      Finsupp.equivFunOnFinite.symm (fun i => (α i : ℕ))
    have hev : Function.Injective ev := by
      intro α β hαβ
      funext i
      apply Fin.ext
      have := congrArg (fun d : Fin t →₀ ℕ => d i) hαβ
      simpa [ev] using this
    let p : MvPolynomial (Fin t) (ResidueField R) :=
      ∑ α, MvPolynomial.monomial (ev α) (residue R (c α))
    have hp : MvPolynomial.aeval u p = 0 := by
      rw [← hZres, hZ]
      simp only [p, map_sum, MvPolynomial.aeval_monomial, map_mul, map_prod, map_pow, hwV]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), hres]
      simp [ev]
    have hp0 : p = 0 := hu.eq_zero_of_aeval_eq_zero p hp
    have hcoef : MvPolynomial.coeff (ev α0) p = residue R (c α0) := by
      simp only [p, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_eq_single α0]
      · simp
      · intro β _ hβ
        rw [if_neg]
        exact fun h' => hβ (hev h')
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [hp0, MvPolynomial.coeff_zero_apply] at hcoef
    exact (residue_eq_zero_iff _).1 hcoef.symm
  obtain ⟨q, -, hq⟩ := weakIzumi_filtration_bound t hemb (valuationLevelIdeal v h1) (valuationLevelIdeal_antitone v h1)
    (valuationLevelIdeal_mul_le v h1) (maximalIdeal_le_valuationLevelIdeal_one v h1 hm) (valuationLevelIdeal_one_le_maximalIdeal v h1)
    C hC1 P hP hind
  exact ⟨q, fun f hf => hq ((mem_valuationLevelIdeal v h1).2 hf)⟩

theorem weakIzumiBound : WeakIzumiBound.{u} := by
  intro k R _ _ _ _ _ _ _ v hdiv
  obtain ⟨h1, hm, -, n, hdim, htr⟩ := hdiv
  exact weakIzumiBound_of_regularLocal v h1 hm n hdim htr

theorem nilpotentCotangentOfDerivationRaisesValuation : NilpotentCotangentOfDerivationRaisesValuation.{u} := by
  intro k R _ _ _ _ _ _ _ v hdiv D hD
  obtain ⟨q, hq⟩ := weakIzumiBound k R v hdiv
  obtain ⟨h1, -, -, -⟩ := hdiv
  have key : ∀ (N : ℕ) (f : R), v (algebraMap R (FractionRing R) ((⇑D)^[N] f)) ≤
      exp (-(N : ℤ)) := by
    intro N
    induction N with
    | zero => intro f; simpa using h1 f
    | succ N ih =>
      intro f
      rw [Function.iterate_succ_apply']
      calc _ ≤ exp (-1 : ℤ) * v (algebraMap R (FractionRing R) ((⇑D)^[N] f)) := hD _
        _ ≤ exp (-1 : ℤ) * exp (-(N : ℤ)) := mul_le_mul' le_rfl (ih f)
        _ = exp (-((N + 1 : ℕ) : ℤ)) := by rw [← exp_add]; congr 1; push_cast; ring
  exact ⟨q, fun f _ => hq _ (key q f)⟩

end Foliation.Algebra
