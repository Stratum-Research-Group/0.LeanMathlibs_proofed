import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.CompleteDomainFiniteOverNormal
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType

open PowerSeries

theorem coeff_pow_char {R : Type u} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (g : R⟦X⟧) (m : ℕ) :
    coeff m (g ^ p) = if p ∣ m then (coeff (m / p) g) ^ p else 0 := by
  have : CharP R⟦X⟧ p := charP_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective p
  conv_lhs => rw [eq_X_pow_mul_shift_add_trunc (m + 1) g]
  rw [add_pow_char, mul_pow, ← pow_mul, map_add, coeff_X_pow_mul', if_neg (by nlinarith [hp.out.two_le]),
    zero_add, ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_frobenius_expand,
    Polynomial.coeff_map, Polynomial.coeff_expand hp.out.pos, frobenius_def]
  split_ifs with h
  · rw [coeff_trunc, if_pos (lt_of_le_of_lt (Nat.div_le_self m p) (Nat.lt_succ_self m))]
  · exact zero_pow hp.out.ne_zero

theorem frobenius_finite_of_twist {S : Type u} [CommRing S] (p : ℕ) [ExpChar S p]
    (h : Module.Finite S (Twist (frobenius S p) S)) : (frobenius S p).Finite := by
  unfold RingHom.Finite
  exact h

theorem frobenius_finite_powerSeries {R : Type u} [CommRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p]
    [CharP R⟦X⟧ p] (hfr : (frobenius R p).Finite) : (frobenius R⟦X⟧ p).Finite := by
  classical
  obtain ⟨T, hT⟩ := (finite_twist_self (frobenius R p) hfr).fg_top
  have hdec : ∀ r : R, ∃ c : Twist (frobenius R p) R → R, r = ∑ t ∈ T, (c t) ^ p * ofTwist (frobenius R p) t := by
    intro r
    have hr : toTwist (frobenius R p) r ∈ Submodule.span R (T : Set (Twist (frobenius R p) R)) :=
      hT ▸ Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hr
    exact ⟨c, (congrArg (ofTwist (frobenius R p)) hc).symm⟩
  choose c hc using hdec
  let gen : Twist (frobenius R p) R × ℕ → R⟦X⟧ := fun ti => C (ofTwist (frobenius R p) ti.1) * X ^ ti.2
  let G : Finset (Twist (frobenius R⟦X⟧ p) R⟦X⟧) :=
    (T ×ˢ Finset.range p).image (fun ti => toTwist (frobenius R⟦X⟧ p) (gen ti))
  apply frobenius_finite_of_twist
  refine ⟨⟨G, ?_⟩⟩
  rw [eq_top_iff]
  intro f' _
  let f : R⟦X⟧ := ofTwist (frobenius R⟦X⟧ p) f'
  let g : ℕ → Twist (frobenius R p) R → R⟦X⟧ := fun i t => mk fun l => c (coeff (p * l + i) f) t
  have key : f = ∑ i ∈ Finset.range p, ∑ t ∈ T, (g i t) ^ p * gen (t, i) := by
    ext m
    simp only [map_sum]
    have hterm : ∀ i t, coeff m ((g i t) ^ p * gen (t, i)) =
        if i ≤ m ∧ p ∣ m - i then ofTwist (frobenius R p) t * (c (coeff (p * ((m - i) / p) + i) f) t) ^ p
        else 0 := by
      intro i t
      have : (g i t) ^ p * gen (t, i) = C (ofTwist (frobenius R p) t) * (X ^ i * (g i t) ^ p) := by
        simp only [gen]; ring
      rw [this, coeff_C_mul, coeff_X_pow_mul']
      by_cases h1 : i ≤ m
      · rw [if_pos h1, coeff_pow_char]
        by_cases h2 : p ∣ m - i
        · rw [if_pos h2, if_pos ⟨h1, h2⟩, coeff_mk]
        · rw [if_neg h2, if_neg (fun h => h2 h.2), mul_zero]
      · rw [if_neg h1, if_neg (fun h => h1 h.1), mul_zero]
    simp only [hterm]
    rw [Finset.sum_eq_single (m % p)]
    · have h1 : m % p ≤ m := Nat.mod_le m p
      have h2 : p ∣ m - m % p := Nat.dvd_sub_mod m
      have h3 : p * ((m - m % p) / p) + m % p = m := by
        rw [Nat.mul_div_cancel' h2, Nat.sub_add_cancel h1]
      simp only [if_pos (And.intro h1 h2), h3]
      conv_lhs => rw [hc (coeff m f)]
      exact Finset.sum_congr rfl fun t _ => mul_comm _ _
    · intro i hi hne
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg]
      rintro ⟨h1, ⟨k, hk⟩⟩
      have hm : m = p * k + i := by rw [← hk, Nat.sub_add_cancel h1]
      apply hne
      rw [hm, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.mod_lt m hp.out.pos)) h
  have : f' = ∑ i ∈ Finset.range p, ∑ t ∈ T, (g i t) • toTwist (frobenius R⟦X⟧ p) (gen (t, i)) := key
  rw [this]
  refine Submodule.sum_mem _ fun i hi => Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(t, i), Finset.mem_product.mpr ⟨ht, hi⟩, rfl⟩))

theorem frobenius_finite_of_ringEquiv {S T : Type u} [CommRing S] [CommRing T] (p : ℕ) [ExpChar S p]
    [ExpChar T p] (e : S ≃+* T) (h : (frobenius S p).Finite) : (frobenius T p).Finite := by
  have hf : frobenius T p = ((e : S →+* T).comp (frobenius S p)).comp (e.symm : T →+* S) := by
    ext x; simp [frobenius_def]
  rw [hf]
  exact (RingHom.Finite.of_surjective _ e.surjective).comp h |>.comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

theorem frobenius_finite_mvPowerSeries {κ : Type u} [CommRing κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
    (hF : (frobenius κ p).Finite) : ∀ (n : ℕ) [CharP (MvPowerSeries (Fin n) κ) p],
      (frobenius (MvPowerSeries (Fin n) κ) p).Finite
  | 0, _ => frobenius_finite_of_ringEquiv p (MvPowerSeries.isEmptyEquiv (Fin 0) κ).toRingEquiv.symm hF
  | n + 1, _ => by
    have : CharP (MvPowerSeries (Fin n) κ) p :=
      charP_of_injective_ringHom (f := MvPowerSeries.C) MvPowerSeries.C_injective p
    have : CharP (MvPowerSeries (Fin n) κ)⟦X⟧ p :=
      charP_of_injective_ringHom (f := PowerSeries.C) PowerSeries.C_injective p
    have ih := frobenius_finite_mvPowerSeries p hF n
    exact frobenius_finite_of_ringEquiv p (MvPowerSeries.finSuccEquiv κ n).toRingEquiv.symm
      (frobenius_finite_powerSeries p ih)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.FiniteIntegralClosureOfFiniteType

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings

theorem mvPowerSeriesFrobeniusFinite : MvPowerSeriesFrobeniusFinite.{u} := by
  intro p _ κ _ _ hF n _
  exact FiniteIntegralClosureOfFiniteType.frobenius_finite_mvPowerSeries p hF n

theorem mvPowerSeriesIntegrallyClosed_of_powerSeriesIntegrallyClosed (h : PowerSeriesIntegrallyClosed.{u}) : MvPowerSeriesIntegrallyClosed.{u} := by
  intro O _ _ _ _ n
  induction n with
  | zero => exact IsIntegrallyClosed.of_equiv (MvPowerSeries.isEmptyEquiv (Fin 0) O).toRingEquiv.symm
  | succ n ih =>
    have : IsDomain (MvPowerSeries (Fin n) O) := NoZeroDivisors.to_isDomain _
    have := h (MvPowerSeries (Fin n) O)
    exact IsIntegrallyClosed.of_equiv (MvPowerSeries.finSuccEquiv O n).toRingEquiv.symm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings
