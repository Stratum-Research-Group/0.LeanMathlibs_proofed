import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Polynomial
open scoped nonZeroDivisors

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

noncomputable def bigradedMonomialLinear (ν : ℕ × ℕ) : A →ₗ[A] AddMonoidAlgebra K (ℕ × ℕ) where
  toFun a := bigradedMonomial ν (algebraMap A K a)
  map_add' a b := by simp [bigradedMonomial, AddMonoidAlgebra.single_add]
  map_smul' a b := by simp [bigradedMonomial, Algebra.smul_def]

theorem bigradedMonomialLinear_apply (ν : ℕ × ℕ) (a : A) : bigradedMonomialLinear (K := K) ν a = bigradedMonomial ν (algebraMap A K a) := rfl

theorem bigradedMonomial_mul (ν μ : ℕ × ℕ) (x y : K) : bigradedMonomial ν x * bigradedMonomial μ y = bigradedMonomial (ν + μ) (x * y) :=
  AddMonoidAlgebra.single_mul_single _ _ _ _

theorem bigradedMonomial_pow (ν : ℕ × ℕ) (x : K) (m : ℕ) : bigradedMonomial ν x ^ m = bigradedMonomial (m • ν) (x ^ m) :=
  AddMonoidAlgebra.single_pow _ _ _

theorem algebraMap_eq_bigradedMonomial_zero (a : A) :
    algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) a = bigradedMonomial 0 (algebraMap A K a) := by
  rw [AddMonoidAlgebra.coe_algebraMap]; rfl

theorem bigradedMonomialLinear_mem_mul (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) {I J : Ideal A} {μ μ' : ℕ × ℕ}
    (hI : ∀ a ∈ I, bigradedMonomialLinear (K := K) μ a ∈ S) (hJ : ∀ b ∈ J, bigradedMonomialLinear (K := K) μ' b ∈ S) :
    ∀ h ∈ I * J, bigradedMonomialLinear (K := K) (μ + μ') h ∈ S := by
  intro h hh
  refine Submodule.mul_induction_on hh (fun a ha b hb => ?_) (fun x y hx hy => ?_)
  · have := S.mul_mem (hI a ha) (hJ b hb)
    rw [bigradedMonomialLinear_apply, bigradedMonomialLinear_apply, bigradedMonomial_mul, ← map_mul] at this
    exact this
  · rw [map_add]; exact S.add_mem hx hy

theorem bigradedMonomialLinear_mem_pow (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) {I : Ideal A} {μ : ℕ × ℕ}
    (hI : ∀ a ∈ I, bigradedMonomialLinear (K := K) μ a ∈ S) : ∀ m : ℕ, ∀ h ∈ I ^ m, bigradedMonomialLinear (K := K) (m • μ) h ∈ S
  | 0, h, _ => by
    rw [bigradedMonomialLinear_apply, zero_nsmul, ← algebraMap_eq_bigradedMonomial_zero]; exact S.algebraMap_mem h
  | m + 1, h, hh => by
    rw [pow_succ] at hh
    rw [succ_nsmul]
    exact bigradedMonomialLinear_mem_mul S (bigradedMonomialLinear_mem_pow S hI m) hI h hh

theorem integralOverIdeal_algebraMap_of_mem (J : Ideal A) {g : A} (hg : g ∈ J) : Rees.IsIntegralOverIdeal (K := K) J (algebraMap A K g) := by
  refine ⟨0, fun i => if i = 1 then -g else 0, fun i => ?_, ?_⟩
  · show (if i = 1 then -g else 0) ∈ J ^ i
    split_ifs with h
    · subst h; simpa using J.neg_mem hg
    · exact Submodule.zero_mem _
  · simp

theorem isIntegral_bigradedMonomial (S : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) {J : Ideal A} {ν : ℕ × ℕ}
    (hJ : ∀ m : ℕ, ∀ h ∈ J ^ m, bigradedMonomialLinear (K := K) (m • ν) h ∈ S) {x : K} (hx : Rees.IsIntegralOverIdeal J x) :
    IsIntegral S (bigradedMonomial ν x) := by
  classical
  obtain ⟨n, a, ha, heq⟩ := hx
  let c : ℕ → S := fun i => ⟨bigradedMonomialLinear ((i + 1) • ν) (a (i + 1)), hJ _ _ (ha _)⟩
  refine ⟨X ^ (n + 1) + ∑ i ∈ Finset.range (n + 1), C (c i) * X ^ (n - i), ?_, ?_⟩
  · apply monic_X_pow_add
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro i _
    refine lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) ?_
    exact_mod_cast (by omega : n - i < n + 1)
  · have hc : ∀ i ∈ Finset.range (n + 1), (algebraMap S _ (c i)) * bigradedMonomial ν x ^ (n - i) =
        AddMonoidAlgebra.singleAddHom ((n + 1) • ν) (algebraMap A K (a (i + 1)) * x ^ (n - i)) := by
      intro i hi
      have hi' : (i + 1) + (n - i) = n + 1 := by have := Finset.mem_range.1 hi; omega
      show bigradedMonomial ((i + 1) • ν) (algebraMap A K (a (i + 1))) * bigradedMonomial ν x ^ (n - i) = _
      rw [bigradedMonomial_pow, bigradedMonomial_mul, ← add_nsmul, hi']; rfl
    rw [eval₂_add, eval₂_X_pow, eval₂_finsetSum]
    simp only [eval₂_mul, eval₂_C, eval₂_X_pow]
    rw [Finset.sum_congr rfl hc, ← map_sum, bigradedMonomial_pow]
    show AddMonoidAlgebra.singleAddHom _ (x ^ (n + 1)) + _ = 0
    rw [← map_add, heq, map_zero]

end

section

attribute [local instance] Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization A⁰ K]

abbrev MinimalPrimeResidueField (P : minimalPrimes A) : Type u := FractionRing (A ⧸ (P : Ideal A))

abbrev MinimalPrimeBigradedPolynomial (P : minimalPrimes A) : Type u := AddMonoidAlgebra (MinimalPrimeResidueField P) (ℕ × ℕ)

instance MinimalPrimeBigradedPolynomial.instIsDomain (P : minimalPrimes A) : IsDomain (MinimalPrimeBigradedPolynomial P) := inferInstance

def MinimalPrimeBigradedFractionField (P : minimalPrimes A) : Type u := FractionRing (MinimalPrimeBigradedPolynomial P)

noncomputable instance MinimalPrimeBigradedFractionField.instField (P : minimalPrimes A) : Field (MinimalPrimeBigradedFractionField P) :=
  inferInstanceAs (Field (FractionRing (MinimalPrimeBigradedPolynomial P)))

noncomputable instance MinimalPrimeBigradedFractionField.instAlgebra (P : minimalPrimes A) : Algebra (MinimalPrimeBigradedPolynomial P) (MinimalPrimeBigradedFractionField P) :=
  inferInstanceAs (Algebra (MinimalPrimeBigradedPolynomial P) (FractionRing (MinimalPrimeBigradedPolynomial P)))

instance MinimalPrimeBigradedFractionField.instIsFractionRing (P : minimalPrimes A) : IsFractionRing (MinimalPrimeBigradedPolynomial P) (MinimalPrimeBigradedFractionField P) :=
  inferInstanceAs (IsFractionRing (MinimalPrimeBigradedPolynomial P) (FractionRing (MinimalPrimeBigradedPolynomial P)))

theorem algebraMap_minimalPrimeResidueField_eq_zero_iff (P : minimalPrimes A) (a : A) : algebraMap A (MinimalPrimeResidueField P) a = 0 ↔ a ∈ (P : Ideal A) := by
  rw [IsScalarTower.algebraMap_apply A (A ⧸ (P : Ideal A)) (MinimalPrimeResidueField P),
    map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem]

theorem isUnit_algebraMap_nonZeroDivisor_minimalPrimeResidueField (P : minimalPrimes A) (s : A⁰) : IsUnit (algebraMap A (MinimalPrimeResidueField P) s) :=
  isUnit_iff_ne_zero.2 fun h =>
    notMem_nonZeroDivisors_of_mem_mem_minimalPrimes ((algebraMap_minimalPrimeResidueField_eq_zero_iff P s).1 h) P.2 s.2

noncomputable def toMinimalPrimeResidueField (P : minimalPrimes A) : K →+* MinimalPrimeResidueField P := IsLocalization.lift (M := A⁰) (isUnit_algebraMap_nonZeroDivisor_minimalPrimeResidueField P)

theorem toMinimalPrimeResidueField_algebraMap (P : minimalPrimes A) (a : A) : toMinimalPrimeResidueField (K := K) P (algebraMap A K a) = algebraMap A (MinimalPrimeResidueField P) a :=
  IsLocalization.lift_eq _ _

noncomputable def toMinimalPrimeFractionField (P : minimalPrimes A) : AddMonoidAlgebra K (ℕ × ℕ) →+* MinimalPrimeBigradedFractionField P :=
  (algebraMap (MinimalPrimeBigradedPolynomial P) (MinimalPrimeBigradedFractionField P)).comp (AddMonoidAlgebra.mapRingHom _ (toMinimalPrimeResidueField (K := K) P))

theorem toMinimalPrimeFractionField_bigradedMonomial (P : minimalPrimes A) (ν : ℕ × ℕ) (x : K) :
    toMinimalPrimeFractionField P (bigradedMonomial ν x) = algebraMap (MinimalPrimeBigradedPolynomial P) (MinimalPrimeBigradedFractionField P) (AddMonoidAlgebra.single ν (toMinimalPrimeResidueField P x)) := by
  simp only [toMinimalPrimeFractionField, RingHom.comp_apply, bigradedMonomial, AddMonoidAlgebra.mapRingHom_single]

theorem eq_zero_of_toMinimalPrimeResidueField_eq_zero [IsReduced A] (x : K) (h : ∀ P : minimalPrimes A, toMinimalPrimeResidueField P x = 0) : x = 0 := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj A⁰ x
  have ha : a = 0 := by
    have hmem : a ∈ sInf (⊥ : Ideal A).minimalPrimes := by
      refine Ideal.mem_sInf.2 fun P hP => ?_
      have := congrArg (toMinimalPrimeResidueField (K := K) ⟨P, hP⟩) hs
      rw [map_mul, h, zero_mul, toMinimalPrimeResidueField_algebraMap] at this
      exact (algebraMap_minimalPrimeResidueField_eq_zero_iff ⟨P, hP⟩ a).1 this.symm
    rwa [Ideal.sInf_minimalPrimes, Ideal.radical_bot_of_isReduced, Ideal.mem_bot] at hmem
  simp only [ha, map_zero] at hs
  exact (IsLocalization.map_units K s).mul_left_eq_zero.1 hs

theorem eq_zero_of_toMinimalPrimeFractionField_eq_zero [IsReduced A] (z : AddMonoidAlgebra K (ℕ × ℕ)) (h : ∀ P : minimalPrimes A, toMinimalPrimeFractionField P z = 0) :
    z = 0 := by
  apply AddMonoidAlgebra.ext
  ext m
  refine eq_zero_of_toMinimalPrimeResidueField_eq_zero (A := A) _ fun P => ?_
  have h1 : AddMonoidAlgebra.mapRingHom _ (toMinimalPrimeResidueField (K := K) P) z = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective _ (MinimalPrimeBigradedFractionField P))).1 (h P)
  have := congrArg (fun w => AddMonoidAlgebra.coeff w m) h1
  simpa [AddMonoidAlgebra.coeff_mapRingHom] using this

end

section

attribute [local instance] Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

theorem fg_bireesSubalgebra_over_perfectField (k : Type u) [Field k] [PerfectField k] {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]
    [Algebra k A] [Algebra.FiniteType k A] [IsLocalization A⁰ K] (𝔠 IS : Ideal A) (Q : BigradedData A K)
    (hQ : Rees.IsReesData Q 𝔠 IS) (R : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) (hRfg : R.FG)
    (hRmem : ∀ n n' : ℕ, ∀ h ∈ 𝔠 ^ (n + n') * IS ^ n', bigradedMonomialLinear (K := K) (n, n') h ∈ R) (P : minimalPrimes A) :
    ∃ (n : ℕ) (e : Fin n → MinimalPrimeBigradedFractionField P), ∀ z ∈ Q.bigradedAlgebra, ∃ c : Fin n → R, toMinimalPrimeFractionField (K := K) P z = ∑ i, toMinimalPrimeFractionField P (c i : AddMonoidAlgebra K (ℕ × ℕ)) * e i := by
  classical
  let ψ : R →+* MinimalPrimeBigradedFractionField P := (toMinimalPrimeFractionField (K := K) P).comp R.val.toRingHom
  let B : Subring (MinimalPrimeBigradedFractionField P) := ψ.range
  let ρ : R →+* B := ψ.rangeRestrict
  have hρ : Function.Surjective ρ := RingHom.rangeRestrict_surjective _
  letI : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A R := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).1 hRfg
  haveI : Algebra.FiniteType k R := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  letI : Algebra k B := (ρ.comp (algebraMap k R)).toAlgebra
  let ρa : R →ₐ[k] B := { ρ with commutes' := fun _ => rfl }
  haveI : Algebra.FiniteType k B := Algebra.FiniteType.of_surjective ρa hρ
  haveI hfin := Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_isDomain k B
  obtain ⟨n, s, hs⟩ := @Module.Finite.exists_fin _ _ _ _ _ hfin
  have hinjB : Function.Injective B.subtype := Subtype.val_injective
  let j : FractionRing B →+* MinimalPrimeBigradedFractionField P := IsFractionRing.lift hinjB
  have hj : ∀ b : B, j (algebraMap B (FractionRing B) b) = b := IsFractionRing.lift_algebraMap hinjB
  let jA : FractionRing B →ₐ[B] MinimalPrimeBigradedFractionField P := { j with commutes' := hj }
  have hψ : (algebraMap B (MinimalPrimeBigradedFractionField P)).comp ρ = (toMinimalPrimeFractionField (K := K) P).comp (algebraMap R (AddMonoidAlgebra K (ℕ × ℕ))) :=
    RingHom.ext fun _ => rfl
  have key : ∀ z ∈ Q.bigradedAlgebra, ∃ w ∈ integralClosure B (FractionRing B), j w = toMinimalPrimeFractionField P z := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨ν, y, hy, rfl⟩ := hx
      have hy' : y ∈ (Q.piece ν : Set K) := hy
      rw [hQ.2 ν] at hy'
      obtain ⟨n₁, n₂⟩ := ν
      have hRJ : ∀ h ∈ 𝔠 ^ (n₁ + n₂) * IS ^ n₂, bigradedMonomialLinear (K := K) (n₁, n₂) h ∈ R := hRmem n₁ n₂
      by_cases hJP : ∃ g ∈ 𝔠 ^ (n₁ + n₂) * IS ^ n₂, g ∉ (P : Ideal A)
      · obtain ⟨g, hgJ, hgP⟩ := hJP
        obtain ⟨⟨a, s⟩, hys⟩ := IsLocalization.surj A⁰ y
        let num : R := ⟨bigradedMonomialLinear (n₁, n₂) (a * g), hRJ _ (Ideal.mul_mem_left _ a hgJ)⟩
        let den : R := algebraMap A R (s * g)
        have hsP : (s : A) ∉ (P : Ideal A) := fun h =>
          notMem_nonZeroDivisors_of_mem_mem_minimalPrimes h P.2 s.2
        have hden : toMinimalPrimeFractionField (K := K) P (den : AddMonoidAlgebra K (ℕ × ℕ)) ≠ 0 := by
          show toMinimalPrimeFractionField (K := K) P (algebraMap A _ (s * g)) ≠ 0
          rw [algebraMap_eq_bigradedMonomial_zero, toMinimalPrimeFractionField_bigradedMonomial, toMinimalPrimeResidueField_algebraMap]
          refine (map_ne_zero_iff _ (IsFractionRing.injective _ (MinimalPrimeBigradedFractionField P))).2 ?_
          rw [Ne, AddMonoidAlgebra.single_eq_zero, algebraMap_minimalPrimeResidueField_eq_zero_iff]
          exact fun h => ((Ideal.IsPrime.mem_or_mem inferInstance h).elim hsP hgP)
        have hdb : ρ den ≠ 0 := fun h => hden (congrArg Subtype.val h)
        let w : FractionRing B := IsLocalization.mk' (FractionRing B) (ρ num)
          (⟨ρ den, mem_nonZeroDivisors_of_ne_zero hdb⟩ : B⁰)
        have e1 : j w * toMinimalPrimeFractionField (K := K) P den = toMinimalPrimeFractionField (K := K) P num := by
          have h1 := IsLocalization.mk'_spec (FractionRing B) (ρ num)
            (⟨ρ den, mem_nonZeroDivisors_of_ne_zero hdb⟩ : B⁰)
          have h2 := congrArg j h1
          rw [map_mul, hj, hj] at h2
          exact h2
        have e2 : toMinimalPrimeFractionField (K := K) P (bigradedMonomial (n₁, n₂) y) * toMinimalPrimeFractionField (K := K) P den = toMinimalPrimeFractionField (K := K) P num := by
          rw [← map_mul]
          congr 1
          show bigradedMonomial (n₁, n₂) y * algebraMap A _ (s * g) = bigradedMonomial (n₁, n₂) (algebraMap A K (a * g))
          rw [algebraMap_eq_bigradedMonomial_zero, bigradedMonomial_mul, add_zero, map_mul, map_mul, ← mul_assoc, hys]
        have hjw : j w = toMinimalPrimeFractionField (K := K) P (bigradedMonomial (n₁, n₂) y) := mul_right_cancel₀ hden (e1.trans e2.symm)
        refine ⟨w, ?_, hjw⟩
        have hintR : IsIntegral R (bigradedMonomial (n₁, n₂) y) := isIntegral_bigradedMonomial R (bigradedMonomialLinear_mem_pow R hRJ) hy'
        have hintE : IsIntegral B (toMinimalPrimeFractionField (K := K) P (bigradedMonomial (n₁, n₂) y)) := IsIntegral.map_of_comp_eq ρ _ hψ hintR
        rw [← hjw] at hintE
        exact (isIntegral_algHom_iff jA jA.toRingHom.injective).1 hintE
      · push Not at hJP
        obtain ⟨N, a, ha, heq⟩ := hy'
        have hΦ : toMinimalPrimeResidueField (K := K) P y = 0 := by
          have h0 : ∀ i ∈ Finset.range (N + 1), toMinimalPrimeResidueField (K := K) P (algebraMap A K (a (i + 1)) * y ^ (N - i)) = 0 := by
            intro i _
            rw [map_mul, toMinimalPrimeResidueField_algebraMap, (algebraMap_minimalPrimeResidueField_eq_zero_iff P _).2 (hJP _ (Ideal.pow_le_self (Nat.succ_ne_zero i) (ha _))),
              zero_mul]
          have := congrArg (toMinimalPrimeResidueField (K := K) P) heq
          rw [map_add, map_sum, Finset.sum_eq_zero h0, add_zero, map_zero, map_pow] at this
          exact pow_eq_zero_iff (Nat.succ_ne_zero N) |>.1 this
        refine ⟨0, Subalgebra.zero_mem _, ?_⟩
        rw [toMinimalPrimeFractionField_bigradedMonomial, hΦ, AddMonoidAlgebra.single_zero, map_zero, map_zero]
    | algebraMap a =>
      refine ⟨algebraMap B (FractionRing B) (ρ (algebraMap A R a)), Subalgebra.algebraMap_mem _ _, ?_⟩
      rw [hj]; rfl
    | add x y _ _ hx hy =>
      obtain ⟨w₁, hw₁, e₁⟩ := hx
      obtain ⟨w₂, hw₂, e₂⟩ := hy
      exact ⟨w₁ + w₂, Subalgebra.add_mem _ hw₁ hw₂, by rw [map_add, map_add, e₁, e₂]⟩
    | mul x y _ _ hx hy =>
      obtain ⟨w₁, hw₁, e₁⟩ := hx
      obtain ⟨w₂, hw₂, e₂⟩ := hy
      exact ⟨w₁ * w₂, Subalgebra.mul_mem _ hw₁ hw₂, by rw [map_mul, map_mul, e₁, e₂]⟩
  refine ⟨n, fun i => j (s i), ?_⟩
  intro z hz
  obtain ⟨w, hw, hwz⟩ := key z hz
  have hmem : (⟨w, hw⟩ : integralClosure B (FractionRing B)) ∈ Submodule.span B (Set.range s) := by
    rw [hs]; exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).1 hmem
  choose r hr using fun i => hρ (c i)
  refine ⟨r, ?_⟩
  have e1 : w = ∑ i, algebraMap B (FractionRing B) (c i) * (s i : FractionRing B) := by
    have := congrArg Subtype.val hc
    simpa [Algebra.smul_def] using this.symm
  rw [← hwz, e1, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, hj, ← hr i]
  rfl

end

section

attribute [local instance] Desingularization.FunctorialResolution.FiniteNormalization.isPrime_of_mem_minimalPrimes

theorem pi_single_sum_minimalPrime {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] [IsLocalization A⁰ K]
    (R : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ))) [DecidableEq (minimalPrimes A)]
    (P : minimalPrimes A) {n : ℕ} (c : Fin n → R) (e : Fin n → MinimalPrimeBigradedFractionField P) :
    letI : Algebra R ((Q : minimalPrimes A) → MinimalPrimeBigradedFractionField Q) :=
      ((RingHom.pi fun Q => toMinimalPrimeFractionField (K := K) Q).comp R.val.toRingHom).toAlgebra
    Pi.single P (∑ i, toMinimalPrimeFractionField (K := K) P (c i : AddMonoidAlgebra K (ℕ × ℕ)) * e i) =
      ∑ i, c i • (Pi.single P (e i) : (Q : minimalPrimes A) → MinimalPrimeBigradedFractionField Q) := by
  letI : Algebra R ((Q : minimalPrimes A) → MinimalPrimeBigradedFractionField Q) :=
    ((RingHom.pi fun Q => toMinimalPrimeFractionField (K := K) Q).comp R.val.toRingHom).toAlgebra
  funext Q
  simp only [Finset.sum_apply, Algebra.smul_def, Pi.mul_apply, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
    RingHom.pi_apply]
  by_cases h : Q = P
  · subst h; simp
  · simp [h]

theorem normalBirees_fg : Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesFiniteType.{u} := by
  intro k _ _ A K _ _ _ _ _ _ _ 𝔠 IS Q hQ
  classical
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  haveI : Finite (minimalPrimes A) := (minimalPrimes.finite_of_isNoetherianRing A).to_subtype
  letI : Fintype (minimalPrimes A) := Fintype.ofFinite _
  obtain ⟨s1, hs1⟩ := (IsNoetherian.noetherian 𝔠 : 𝔠.FG)
  obtain ⟨s2, hs2⟩ := (IsNoetherian.noetherian (𝔠 * IS) : (𝔠 * IS).FG)
  let Rg : Finset (AddMonoidAlgebra K (ℕ × ℕ)) := s1.image (bigradedMonomialLinear (1, 0)) ∪ s2.image (bigradedMonomialLinear (0, 1))
  let R : Subalgebra A (AddMonoidAlgebra K (ℕ × ℕ)) := Algebra.adjoin A (Rg : Set _)
  have hRfg : R.FG := ⟨Rg, rfl⟩
  have hR1 : ∀ c ∈ 𝔠, bigradedMonomialLinear (K := K) (1, 0) c ∈ R := by
    intro c hc
    have : bigradedMonomialLinear (K := K) (1, 0) c ∈ Submodule.map (bigradedMonomialLinear (1, 0)) 𝔠 := Submodule.mem_map_of_mem hc
    rw [← hs1, Submodule.map_span] at this
    refine (Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule R) this
    rintro _ ⟨c', hc', rfl⟩
    exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hc')))
  have hR2 : ∀ c ∈ 𝔠 * IS, bigradedMonomialLinear (K := K) (0, 1) c ∈ R := by
    intro c hc
    have : bigradedMonomialLinear (K := K) (0, 1) c ∈ Submodule.map (bigradedMonomialLinear (0, 1)) (𝔠 * IS) := Submodule.mem_map_of_mem hc
    rw [← hs2, Submodule.map_span] at this
    refine (Submodule.span_le.2 ?_ : _ ≤ Subalgebra.toSubmodule R) this
    rintro _ ⟨c', hc', rfl⟩
    exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc')))
  have hRmem : ∀ n n' : ℕ, ∀ h ∈ 𝔠 ^ (n + n') * IS ^ n', bigradedMonomialLinear (K := K) (n, n') h ∈ R := by
    intro n n' h hh
    rw [pow_add, mul_assoc, ← mul_pow] at hh
    have e : ((n, n') : ℕ × ℕ) = n • (1, 0) + n' • (0, 1) := by ext <;> simp
    rw [e]
    exact bigradedMonomialLinear_mem_mul R (bigradedMonomialLinear_mem_pow R hR1 n) (bigradedMonomialLinear_mem_pow R hR2 n') h hh
  have hRSS : R ≤ Q.bigradedAlgebra := by
    refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have hc' : c ∈ 𝔠 := hs1 ▸ Submodule.subset_span hc
      have : algebraMap A K c ∈ (Q.piece (1, 0) : Set K) := by
        rw [hQ.2]; exact integralOverIdeal_algebraMap_of_mem _ (by simpa using hc')
      exact Q.bigradedMonomial_mem this
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hx
      have hc' : c ∈ 𝔠 * IS := hs2 ▸ Submodule.subset_span hc
      have : algebraMap A K c ∈ (Q.piece (0, 1) : Set K) := by
        rw [hQ.2]; exact integralOverIdeal_algebraMap_of_mem _ (by simpa using hc')
      exact Q.bigradedMonomial_mem this
  let SSR : Submodule R (AddMonoidAlgebra K (ℕ × ℕ)) :=
    { carrier := Q.bigradedAlgebra
      add_mem' := fun ha hb => Q.bigradedAlgebra.add_mem ha hb
      zero_mem' := Q.bigradedAlgebra.zero_mem
      smul_mem' := fun r z hz => by
        rw [Algebra.smul_def]; exact Q.bigradedAlgebra.mul_mem (hRSS r.2) hz }
  let Ω := (P : minimalPrimes A) → MinimalPrimeBigradedFractionField P
  let θΩ : AddMonoidAlgebra K (ℕ × ℕ) →+* Ω := RingHom.pi fun P => toMinimalPrimeFractionField (K := K) P
  letI : Algebra R Ω := (θΩ.comp R.val.toRingHom).toAlgebra
  let θL : AddMonoidAlgebra K (ℕ × ℕ) →ₗ[R] Ω :=
    { toFun := θΩ
      map_add' := map_add θΩ
      map_smul' := fun r z => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]; rfl }
  have hθinj : Function.Injective θL := by
    refine (injective_iff_map_eq_zero θL).2 fun z hz => eq_zero_of_toMinimalPrimeFractionField_eq_zero (A := A) z fun P => ?_
    exact congrFun hz P
  choose n e hrep using fun P => fg_bireesSubalgebra_over_perfectField k 𝔠 IS Q hQ R hRfg hRmem P
  let W : Submodule R Ω :=
    Submodule.span R (Set.range fun p : (Σ P : minimalPrimes A, Fin (n P)) => (Pi.single p.1 (e p.1 p.2) : Ω))
  have hWfg : W.FG := Submodule.fg_span (Set.finite_range _)
  have hle : SSR.map θL ≤ W := by
    rintro _ ⟨z, hz, rfl⟩
    have hsum : θL z = ∑ P, (Pi.single P (toMinimalPrimeFractionField (K := K) P z) : Ω) := (Finset.univ_sum_single _).symm
    rw [hsum]
    refine Submodule.sum_mem _ fun P _ => ?_
    obtain ⟨c, hc⟩ := hrep P z hz
    rw [hc, pi_single_sum_minimalPrime R P c (e P)]
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨P, i⟩, rfl⟩)
  haveI : Algebra.FiniteType A R := (Subalgebra.fg_iff_finiteType R).1 hRfg
  haveI : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing A R
  haveI := isNoetherian_of_fg_of_noetherian W hWfg
  have hmapfg : (SSR.map θL).FG := by
    have h1 : ((SSR.map θL).comap W.subtype).FG := IsNoetherian.noetherian _
    have h2 := h1.map W.subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.2 hle] at h2
  obtain ⟨T, hT⟩ := Submodule.fg_of_fg_map_injective θL hθinj hmapfg
  refine ⟨Rg ∪ T, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with hx | hx
    · exact hRSS (Algebra.subset_adjoin (Finset.mem_coe.2 hx))
    · have : x ∈ SSR := hT ▸ Submodule.subset_span hx
      exact this
  · intro z hz
    have hz' : z ∈ SSR := hz
    clear hz
    rw [← hT] at hz'
    induction hz' using Submodule.span_induction with
    | mem x hx => exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ hx))
    | zero => exact Subalgebra.zero_mem _
    | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
    | smul r x _ hx =>
      rw [Algebra.smul_def]
      refine Subalgebra.mul_mem _ ?_ hx
      exact Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left) r.2

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
