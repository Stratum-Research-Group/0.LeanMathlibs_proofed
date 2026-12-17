import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.SncPullback.StrictNormalCrossingsCotangent
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension IsLocalRing
open scoped BigOperators
universe u

theorem exponents_eq_of_prod_pow_eq_unit_mul {R : Type*} [CommRing R] [IsDomain R] {s : ℕ} (x : Fin s → R) (hp : ∀ l, Prime (x l))
    (hnd : ∀ i j, i ≠ j → ¬ x i ∣ x j) :
    ∀ (n : ℕ) (a b : Fin s → ℕ), ∑ l, a l = n → ∀ w : R, IsUnit w →
      ∏ l, x l ^ a l = w * ∏ l, x l ^ b l → a = b := by
  intro n
  induction n with
  | zero =>
    intro a b ha w hw h
    have ha0 : a = 0 := funext fun l => (Finset.sum_eq_zero_iff.1 ha) l (Finset.mem_univ l)
    subst ha0
    funext j
    by_contra hj
    have hb : x j ∣ ∏ l, x l ^ b l :=
      dvd_trans (dvd_pow_self (x j) (Ne.symm hj)) (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
    have h1 : x j ∣ 1 := by
      have : (1 : R) = w * ∏ l, x l ^ b l := by simpa using h
      rw [this]; exact Dvd.dvd.mul_left hb w
    exact (hp j).not_isUnit (isUnit_of_dvd_one h1)
  | succ n ih =>
    intro a b ha w hw h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc; push Not at hc; simp [hc] at ha
    set a' : Fin s → ℕ := a - Pi.single i 1 with ha'
    have hadec : a = a' + Pi.single i 1 := by
      funext j; by_cases hj : j = i
      · subst hj; simp [ha']; omega
      · simp [ha', Pi.single_eq_of_ne hj]
    have hxa : ∏ l, x l ^ a l = x i * ∏ l, x l ^ a' l := by
      rw [hadec]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.prod_pow_add_single x a' i
    have hdvd : x i ∣ ∏ l, x l ^ b l := by
      have h2 : x i ∣ w * ∏ l, x l ^ b l := by rw [← h, hxa]; exact dvd_mul_right _ _
      rcases (hp i).dvd_or_dvd h2 with h3 | h3
      · exact absurd (isUnit_of_dvd_unit h3 hw) (hp i).not_isUnit
      · exact h3
    obtain ⟨j, -, hj⟩ := ((hp i).dvd_finsetProd_iff _).1 hdvd
    have hbj : b j ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hj; exact (hp i).not_isUnit (isUnit_of_dvd_one hj)
    have hij : i = j := by
      by_contra hne; exact hnd i j hne ((hp i).dvd_of_dvd_pow hj)
    subst hij
    set b' : Fin s → ℕ := b - Pi.single i 1 with hb'
    have hbdec : b = b' + Pi.single i 1 := by
      funext j; by_cases hj : j = i
      · subst hj; simp [hb']; omega
      · simp [hb', Pi.single_eq_of_ne hj]
    have hxb : ∏ l, x l ^ b l = x i * ∏ l, x l ^ b' l := by
      rw [hbdec]; exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.DvdMonomialIsUnitMulMonomial.prod_pow_add_single x b' i
    rw [hxa, hxb, mul_left_comm] at h
    have h4 := mul_left_cancel₀ (hp i).ne_zero h
    have hsum : ∑ l, a' l = n := by
      have : ∑ l, a l = ∑ l, a' l + 1 := by
        rw [hadec]; simp only [Pi.add_apply]; rw [Finset.sum_add_distrib]; simp
      omega
    have := ih a' b' hsum w hw h4
    rw [hadec, hbdec, this]

theorem prime_and_not_dvd_of_isPartOfRegularSystemOfParameters {R : Type*} [CommRing R] [IsRegularLocalRing R] {s : ℕ} (x : Fin s → R)
    (hx : IsPartOfRegularSystemOfParameters x) : (∀ l, Prime (x l)) ∧ ∀ i j, i ≠ j → ¬ x i ∣ x j := by
  obtain ⟨hm, hli⟩ := hx
  refine ⟨fun l => ?_, fun i j hij hd => ?_⟩
  · have hne : x l ≠ 0 := by
      intro h0
      apply IsRegularLocalRing.notMem_maximalIdeal_sq x hm hli l
      rw [h0]; exact Submodule.zero_mem _
    exact (Ideal.span_singleton_prime hne).mp (IsRegularLocalRing.isPrime_span_singleton x hm hli l)
  · exact IsRegularLocalRing.notMem_span_singleton x hm hli hij (Ideal.mem_span_singleton.2 hd)

theorem coe_prod_zpow_eq_prod_pow_toNat {K : Type*} [Field K] {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ((∏ i, e i ^ a i : Kˣ) : K) = ∏ i, (e i : K) ^ (a i).toNat := by
  rw [Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [show a i = ((a i).toNat : ℤ) from (Int.toNat_of_nonneg (ha i)).symm]
  rw [zpow_natCast, Units.val_pow_eq_pow_val]

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial
