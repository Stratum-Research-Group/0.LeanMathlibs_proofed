import Desingularization.LogResolution.FFiniteResolution.PBasis.ResiduePBasis.PIndependentExtension
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PBasisComponents

variable (p : ℕ) [hp : Fact p.Prime] {K : Type*} [Field K] (v : Valuation K ℝ≥0)

theorem exists_prod_zpow_eq_pMonomial_mul_pow {m : ℕ} (x : Fin m → K) (hx : ∀ i, x i ≠ 0) (n : Fin m → ℤ) :
    ∃ (b : Fin m → Fin p) (y : K), y ≠ 0 ∧ ∏ i, x i ^ n i = pMonomial p x b * y ^ p := by
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  let b : Fin m → Fin p := fun i => ⟨(n i % p).toNat, by
    have h1 := Int.emod_nonneg (n i) hp0.ne'
    have h2 := Int.emod_lt_of_pos (n i) hp0
    omega⟩
  refine ⟨b, ∏ i, x i ^ (n i / p), Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx i), ?_⟩
  rw [pMonomial, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hb : ((b i : ℕ) : ℤ) = n i % p := by
    simp only [b]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ hp0.ne')
  have : n i = ((b i : ℕ) : ℤ) + (n i / p) * (p : ℤ) := by
    rw [hb]; exact (Int.emod_add_ediv_mul _ _).symm
  conv_lhs => rw [this]
  rw [zpow_add₀ (hx i), zpow_mul]
  simp only [zpow_natCast]

theorem le_finrank_of_values_independent_mod_pow [CharP K p] (hf : Module.Finite (frobeniusFieldRange p K) K) {m : ℕ} (x : Fin m → K) (hx0 : ∀ i, x i ≠ 0)
    (hx : ∀ (a : Fin m → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0) :
    m ≤ Module.finrank (frobeniusFieldRange p K) K := by
  have h := isPIndependent_sum_elim_of_residue_of_value p v (Fin.elim0 : Fin 0 → K) x (fun i => i.elim0) ?_ hx0 hx
  · have := card_le_finrank_of_isPIndependent p hf h
    simpa using this
  · intro a _ ha I
    rw [Fintype.sum_unique] at ha
    have hI : (default : Fin 0 → Fin p) = I := Subsingleton.elim _ _
    simp only [pMonomial, Finset.univ_eq_empty, Finset.prod_empty, one_mul, map_pow] at ha
    have key : v (a I) ^ p < 1 := by convert ha using 4
    by_contra hc
    push Not at hc
    exact absurd key (not_lt.2 (one_le_pow₀ hc))

theorem exists_isValueGroupModPBasis_val_le_one [CharP K p] (hf : Module.Finite (frobeniusFieldRange p K) K) :
    ∃ (c : ℕ) (x : Fin c → K), Desingularization.LogResolution.FFiniteRings.GroundFieldChange.IsValueGroupModPBasis p v x ∧ ∀ i, v (x i) ≤ 1 := by
  classical
  let VI : ℕ → Prop := fun m => ∃ x : Fin m → K, (∀ i, x i ≠ 0 ∧ v (x i) ≤ 1) ∧
    ∀ (a : Fin m → Fin p) (z : K), (∏ i, v (x i) ^ (a i : ℕ)) = v z ^ p → a = 0
  have hP0 : VI 0 := ⟨Fin.elim0, fun i => i.elim0, fun a _ _ => funext fun i => i.elim0⟩
  obtain ⟨m, hspec, hgr⟩ : ∃ m, VI m ∧ ∀ n, m < n → n ≤ Module.finrank (frobeniusFieldRange p K) K → ¬ VI n :=
    ⟨_, Nat.findGreatest_spec (Nat.zero_le _) hP0, fun n h1 h2 => Nat.findGreatest_is_greatest h1 h2⟩
  obtain ⟨x, hx1, hx⟩ := hspec
  have hx0 : ∀ i, x i ≠ 0 := fun i => (hx1 i).1
  have hvx : ∀ i, v (x i) ≠ 0 := fun i => (Valuation.ne_zero_iff v).2 (hx0 i)
  refine ⟨m, x, ⟨hx0, ?_, hx⟩, fun i => (hx1 i).2⟩
  intro g hg
  by_contra hns
  obtain ⟨g', hg'0, hg'1, hg'ns⟩ : ∃ g' : K, g' ≠ 0 ∧ v g' ≤ 1 ∧
      ¬ ∃ (a : Fin m → Fin p) (z : K), z ≠ 0 ∧ v g' = (∏ i, v (x i) ^ (a i : ℕ)) * v z ^ p := by
    by_cases hg1 : v g ≤ 1
    · exact ⟨g, hg, hg1, hns⟩
    · push Not at hg1
      have hA : v g ≠ 0 := (Valuation.ne_zero_iff v).2 hg
      refine ⟨g * g⁻¹ ^ p, mul_ne_zero hg (pow_ne_zero _ (inv_ne_zero hg)), ?_, ?_⟩
      · rw [map_mul, map_pow, map_inv₀]
        have h1 : (v g)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hg1.le
        have h2 : (v g)⁻¹ ^ p ≤ (v g)⁻¹ := pow_le_of_le_one zero_le h1 hp.out.ne_zero
        calc v g * (v g)⁻¹ ^ p ≤ v g * (v g)⁻¹ := by gcongr
          _ = 1 := mul_inv_cancel₀ hA
      · rintro ⟨a, z, hz, h⟩
        apply hns
        refine ⟨a, z * g, mul_ne_zero hz hg, ?_⟩
        rw [map_mul, map_pow, map_inv₀] at h
        have : v g = v g * (v g)⁻¹ ^ p * v g ^ p := by
          rw [inv_pow, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hA), mul_one]
        rw [this, h, map_mul, mul_pow]
        ring
  have hA : v g' ≠ 0 := (Valuation.ne_zero_iff v).2 hg'0
  have hVI : VI (m + 1) := by
    refine ⟨Fin.cons g' x, fun i => ?_, ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp [hg'0, hg'1]
      · simpa using hx1 j
    intro a z h
    rw [Fin.prod_univ_succ] at h
    simp only [Fin.cons_zero, Fin.cons_succ] at h
    by_cases h0 : (a 0 : ℕ) = 0
    · rw [h0, pow_zero, one_mul] at h
      have ht := hx (fun j => a j.succ) z h
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact Fin.ext h0
      · exact congrFun ht j
    · exfalso
      apply hg'ns
      set k := (a 0 : ℕ) with hkdef
      have hk : 0 < k := Nat.pos_of_ne_zero h0
      have hkp : k < p := (a 0).isLt
      have hcop : Nat.Coprime k p :=
        Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 (Nat.not_dvd_of_pos_of_lt hk hkp))
      obtain ⟨k', -, hk'⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hp.out.one_lt
      set q := k * k' / p
      have hkk : k * k' = 1 + p * q := by
        have h1 := Nat.div_add_mod (k * k') p
        rw [hk'] at h1
        show k * k' = 1 + p * (k * k' / p)
        linarith
      set Mx := ∏ j, v (x j) ^ (a j.succ : ℕ) with hMxdef
      have hMx : Mx ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hvx j)
      have hz : z ≠ 0 := by
        rintro rfl
        rw [map_zero, zero_pow hp.out.ne_zero] at h
        exact mul_ne_zero (pow_ne_zero _ hA) hMx h
      obtain ⟨b, y, hy, hby⟩ := exists_prod_zpow_eq_pMonomial_mul_pow p x hx0 (fun j => -(((a j.succ : ℕ) * k' : ℕ) : ℤ))
      have hN : v (∏ j, x j ^ (-(((a j.succ : ℕ) * k' : ℕ) : ℤ))) = (Mx ^ k')⁻¹ := by
        rw [map_prod]
        simp only [zpow_neg, map_inv₀, zpow_natCast, map_pow]
        rw [Finset.prod_inv_distrib, hMxdef, ← Finset.prod_pow]
        congr 1
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [pow_mul]
      have e1 : (∏ j, v (x j) ^ (b j : ℕ)) * v y ^ p = (Mx ^ k')⁻¹ := by
        rw [← hN, hby, map_mul, map_pow, pMonomial, map_prod]
        simp only [map_pow]
      have e2 : v g' ^ (k * k') * Mx ^ k' = v z ^ (p * k') := by
        rw [pow_mul, pow_mul, ← mul_pow, h]
      refine ⟨b, y * z ^ k' / g' ^ q, div_ne_zero (mul_ne_zero hy (pow_ne_zero _ hz)) (pow_ne_zero _ hg'0), ?_⟩
      have hAq : v g' ^ (p * q) ≠ 0 := pow_ne_zero _ hA
      have hMk : Mx ^ k' ≠ 0 := pow_ne_zero _ hMx
      calc v g' = (Mx ^ k')⁻¹ * (v g' ^ (k * k') * Mx ^ k') / v g' ^ (p * q) := by
            rw [hkk]; field_simp; ring
        _ = (Mx ^ k')⁻¹ * v z ^ (p * k') / v g' ^ (p * q) := by rw [e2]
        _ = (∏ j, v (x j) ^ (b j : ℕ)) * v y ^ p * v z ^ (p * k') / v g' ^ (p * q) := by rw [e1]
        _ = (∏ j, v (x j) ^ (b j : ℕ)) * v (y * z ^ k' / g' ^ q) ^ p := by
            simp only [map_div₀, map_mul, map_pow]
            rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k' p, mul_comm q p]
            simp only [mul_div_assoc, mul_assoc]
  obtain ⟨y, hy1, hy⟩ := hVI
  have hb := le_finrank_of_values_independent_mod_pow p v hf y (fun i => (hy1 i).1) hy
  exact hgr (m + 1) (Nat.lt_succ_self m) hb ⟨y, hy1, hy⟩

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.CoefficientFieldExchange.CenterLocalizationPBasis
