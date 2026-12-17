import Desingularization.SemistableReduction.PthRootSeries.NilpotentDerivationExpansion
namespace Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong

open MvPowerSeries

theorem exists_eq_add_mul_of_deriv_eq_one {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A) (d : A →+ A)
    (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (hp : ∀ x ∈ S, d^[p] x = 0) (y : A) (hy : y ∈ S) (hdy : d y = 1) (x : A) (hx : x ∈ S) :
    ∃ c r : A, c ∈ S ∧ d c = 0 ∧ r ∈ S ∧ x = c + y * r := by
  obtain ⟨c, hc, hx'⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero (p := p) S d hleib hy hdy hd p le_rfl x hx (hp x hx)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  subst hk
  refine ⟨c 0, ∑ a ∈ Finset.range k, c (a + 1) * y ^ a, (hc 0).1, (hc 0).2,
    sum_mem fun a _ => mul_mem (hc _).1 (pow_mem hy _), ?_⟩
  rw [hx', Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem exists_mul_eq_pow_mul_of_deriv_mul_eq_zero {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A)
    (d : A →+ A) (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (hp : ∀ x ∈ S, d^[p] x = 0) (y : A) (hy : y ∈ S) (hdy : d y = 1) (x : A) (hx : x ∈ S)
    (hyx : d (y * x) = 0) : ∃ x' : A, x' ∈ S ∧ d x' = 0 ∧ y * x = y ^ p * x' := by
  obtain ⟨c, hc, hx'⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero (p := p) S d hleib hy hdy hd p le_rfl x hx (hp x hx)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  subst hk
  have hyx_eq : y * x = ∑ a ∈ Finset.range k, c a * y ^ (a + 1) + c k * y ^ (k + 1) := by
    rw [hx', Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring
  have htop : d (c k * y ^ (k + 1)) = 0 := by
    rw [map_mul_pow_succ_of_map_eq_zero S d hleib hy hdy (hc k).1 (hc k).2 k, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hsum : ∑ a ∈ Finset.range k, ((a + 1 : ℕ) : A) * c a * y ^ a = 0 := by
    rw [hyx_eq, map_add, htop, add_zero, map_sum] at hyx
    rw [← hyx]
    exact Finset.sum_congr rfl fun a _ =>
      (map_mul_pow_succ_of_map_eq_zero S d hleib hy hdy (hc a).1 (hc a).2 a).symm
  have hz := coeff_eq_zero_of_sum_mul_pow_eq_zero (p := k + 1) S d hleib hy hdy k (by omega)
    (fun a => ((a + 1 : ℕ) : A) * c a)
    (fun a => ⟨mul_mem (natCast_mem S _) (hc _).1, map_natCast_mul_of_map_eq_zero d _ (hc _).2 _⟩)
    (by simpa only [mul_assoc] using hsum)
  have hc0 : ∀ a < k, c a = 0 := fun a ha => by
    calc c a = ((invModNat (k + 1) (a + 1) : ℕ) : A) * ((a + 1 : ℕ) : A) * c a := by
          rw [natCast_invModNat_mul (p := k + 1) (a + 1) (by omega) (by omega), one_mul]
      _ = 0 := by rw [mul_assoc, hz a ha, mul_zero]
  refine ⟨c k, (hc k).1, (hc k).2, ?_⟩
  rw [hyx_eq, Finset.sum_eq_zero fun a ha => by rw [hc0 a (Finset.mem_range.1 ha), zero_mul],
    zero_add, mul_comm]

theorem prod_pow_zero_at_var_eq {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ) (e : σ →₀ ℕ) :
    (e.prod fun s n => (if s = m₀ then (0 : MvPowerSeries σ R) else X s) ^ n) =
      if e m₀ = 0 then monomial e 1 else 0 := by
  split_ifs with h
  · rw [monomial_one_eq]
    refine Finsupp.prod_congr fun s hs => ?_
    have : s ≠ m₀ := fun hs' => (Finsupp.mem_support_iff.1 hs) (hs' ▸ h)
    rw [if_neg this]
  · refine Finset.prod_eq_zero (i := m₀) (Finsupp.mem_support_iff.2 h) ?_
    dsimp only
    rw [if_pos rfl, zero_pow h]

theorem coeff_subst_zero_at_var {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ)
    (G : MvPowerSeries σ R) (I : σ →₀ ℕ) :
    coeff I (subst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) G) =
      if I m₀ = 0 then coeff I G else 0 := by
  have ha : HasSubst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) :=
    hasSubst_of_constantCoeff_zero fun s => by split_ifs <;> simp
  rw [coeff_subst ha]
  simp_rw [prod_pow_zero_at_var_eq]
  rw [finsum_eq_single _ I]
  · by_cases h : I m₀ = 0 <;> simp [h]
  · intro e he
    by_cases h : e m₀ = 0
    · simp [h, coeff_monomial_ne (Ne.symm he)]
    · simp [h]

theorem eq_subst_zero_at_var_add_X_mul {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ)
    (G : MvPowerSeries σ R) : G = subst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) G +
      X m₀ * (show MvPowerSeries σ R from fun I => coeff (I + Finsupp.single m₀ 1) G) := by
  ext I
  rw [map_add, coeff_subst_zero_at_var, X_def, coeff_monomial_mul]
  by_cases h : I m₀ = 0
  · have hle : ¬ Finsupp.single m₀ 1 ≤ I := fun hle => by
      have := hle m₀; simp [h] at this
    rw [if_pos h, if_neg hle, add_zero]
  · have hle : Finsupp.single m₀ 1 ≤ I := by
      intro s; by_cases hs : s = m₀
      · subst hs; simp; omega
      · simp [Ne.symm hs]
    rw [if_neg h, if_pos hle, zero_add, one_mul]
    change coeff I G = coeff (I - Finsupp.single m₀ 1 + Finsupp.single m₀ 1) G
    rw [tsub_add_cancel_of_le hle]

end Desingularization.SemistableReduction.ArtinSchreierDiscs.HasseDerivativeAlong
