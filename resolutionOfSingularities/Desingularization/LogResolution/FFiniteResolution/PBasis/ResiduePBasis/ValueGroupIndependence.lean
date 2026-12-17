import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.GroundFieldChangePropositions
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

theorem multiplicativelyIndependentValues_of_isValueGroupModPBasis (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] (v : Valuation K ℝ≥0) {c : ℕ}
    (x : Fin c → K) (h : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x) : Desingularization.MultiplicativelyIndependentValues v x := by
  obtain ⟨hx0, -, hind⟩ := h
  refine ⟨hx0, ?_⟩
  have hv0 : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx0 i)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  suffices H : ∀ N : ℕ, ∀ a : Fin c → ℤ, ∑ i, (a i).natAbs = N → ∏ i, v (x i) ^ a i = 1 → a = 0 by
    intro a ha
    exact H _ a rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a hN ha
  by_cases hdiv : ∀ i, (p : ℤ) ∣ a i
  · choose b hb using hdiv
    have hprod : (∏ i, v (x i) ^ b i) ^ p = 1 := by
      rw [← ha, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [hb i, ← zpow_natCast, ← zpow_mul, mul_comm]
    have h1 : ∏ i, v (x i) ^ b i = 1 :=
      (pow_eq_one_iff_of_nonneg (by positivity) hp.out.ne_zero).1 hprod
    by_cases hb0 : b = 0
    · funext i
      rw [hb i, hb0]
      simp
    · exfalso
      obtain ⟨j, hj⟩ : ∃ j, b j ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hb0 (funext hc)
      have hlt : ∑ i, (b i).natAbs < N := by
        rw [← hN]
        apply Finset.sum_lt_sum
        · intro i _
          rw [hb i, Int.natAbs_mul]
          exact Nat.le_mul_of_pos_left _ (by simp [hp.out.pos])
        · refine ⟨j, Finset.mem_univ _, ?_⟩
          rw [hb j, Int.natAbs_mul]
          have h3 : 0 < (b j).natAbs := Int.natAbs_pos.2 hj
          have hp2 : 1 < ((p : ℤ)).natAbs := by simp [hp.out.one_lt]
          nlinarith
      exact hb0 (ih _ hlt b rfl h1)
  · push Not at hdiv
    obtain ⟨j, hj⟩ := hdiv
    exfalso
    let r : Fin c → ℕ := fun i => (a i % p).toNat
    let q : Fin c → ℤ := fun i => a i / p
    have hr : ∀ i, (r i : ℤ) = a i % p := fun i => Int.toNat_of_nonneg (Int.emod_nonneg _ hp0)
    have hrlt : ∀ i, r i < p := by
      intro i
      have h1 := Int.emod_lt_of_pos (a i) (by exact_mod_cast hp.out.pos : (0:ℤ) < p)
      have h2 := hr i
      omega
    have hdec : ∀ i, a i = r i + q i * p := fun i => by
      rw [hr i]
      show a i = a i % p + a i / p * p
      exact (Int.emod_add_ediv_mul (a i) p).symm
    have e1 : ∀ i, v (x i) ^ a i = v (x i) ^ (r i : ℤ) * (v (x i) ^ q i) ^ p := by
      intro i
      rw [← zpow_natCast (v (x i) ^ q i), ← zpow_mul, ← zpow_add₀ (hv0 i), hdec i]
    have e2 : (∏ i, v (x i) ^ (r i : ℤ)) * (∏ i, v (x i) ^ q i) ^ p = 1 := by
      rw [← ha, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => (e1 i).symm
    let z : K := ∏ i, x i ^ (-q i)
    have hz : v z = (∏ i, v (x i) ^ q i)⁻¹ := by
      simp only [z, zpow_neg, Finset.prod_inv_distrib, map_inv₀, map_prod, map_zpow₀]
    have key : (∏ i, v (x i) ^ ((⟨r i, hrlt i⟩ : Fin p) : ℕ)) = v z ^ p := by
      rw [hz, inv_pow, ← eq_inv_of_mul_eq_one_left e2]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp
    have := congrFun (hind _ z key) j
    have hrj : r j = 0 := by simpa [Fin.ext_iff] using this
    apply hj
    rw [hdec j, show (r j : ℤ) = 0 by simp [hrj], zero_add]
    exact Dvd.intro_left _ rfl

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
