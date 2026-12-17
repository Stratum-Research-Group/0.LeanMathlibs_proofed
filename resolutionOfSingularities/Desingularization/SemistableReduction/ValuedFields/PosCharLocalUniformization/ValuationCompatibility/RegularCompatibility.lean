import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.ValuationCompatibility.BlowupCompatibility
open IntermediateField
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm

theorem int_eq_of_dvd_of_lt {p m n : ℕ} {k : ℤ} (hm : m < p) (hn : n < p)
    (h : (m : ℤ) - n + p * k = 0) : m = n := by
  have hk : k = 0 := by
    by_contra hk0
    rcases lt_or_gt_of_ne hk0 with hk | hk
    · have : (p : ℤ) * k ≤ -p := by nlinarith
      omega
    · have : (p : ℤ) ≤ p * k := by nlinarith
      omega
  subst hk
  omega

theorem valuation_zpow_eq {G : Type*} [CommGroupWithZero G] (v : G) (hv : v ≠ 0) (m n p : ℕ) (a b : ℤ) :
    v ^ ((m : ℤ) - n + p * (a - b)) = v ^ m * (v ^ a) ^ p / (v ^ n * (v ^ b) ^ p) := by
  rw [zpow_add₀ hv, zpow_sub₀ hv, zpow_mul, zpow_sub₀ (zpow_ne_zero _ hv), ← zpow_mul, ← zpow_mul,
    mul_comm (p : ℤ) a, mul_comm (p : ℤ) b, zpow_mul, zpow_mul]
  simp only [zpow_natCast]
  exact div_mul_div_comm _ _ _ _

theorem compatibility_of_isRegular (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) :
    linkOfEdgeTarget p w C := by
  intro hp hS r s x W θ K hsh hK I I' c c' hcK hc'K hc0 hc'0 heq i
  have hW1 := valuation_eq_one w hsh
  have hWJ : ∀ J : Fin s → Fin p, w (uniformizerMonomial W J) = 1 := by
    intro J; simp [uniformizerMonomial, map_prod, map_pow, hW1]
  have hval : ∀ b ∈ K, b ≠ 0 → ∃ (γ : C) (a : Fin r → ℤ), γ ≠ 0 ∧
      w b = w (γ : Ω) * ∏ i, w (x i) ^ a i := by
    intro b hb hb0
    have hbh : b ∈ henselization w (grothendieckGroup C x W θ) := by rw [← hK]; exact hb
    have hpos : 0 < w b := pos_iff_ne_zero.2 ((w.ne_zero_iff).2 hb0)
    obtain ⟨b0, hb0K, hb0'⟩ := hbh.2 (w b) hpos
    have hwb0 : w b0 = w b := by
      have : b0 = b - (b - b0) := by ring
      rw [this]; exact w.map_sub_eq_of_lt_left hb0'
    have hb00 : b0 ≠ 0 := by
      intro h; rw [h, map_zero] at hwb0; exact hb0 ((w.zero_iff).1 hwb0.symm)
    obtain ⟨γ, a, hγ, hwa⟩ := hsh.2.2.2.1 b0 hb0K hb00
    exact ⟨γ, a, hγ, hwb0 ▸ hwa⟩
  obtain ⟨γ, a, hγ, hwa⟩ := hval c hcK hc0
  obtain ⟨γ', a', hγ', hwa'⟩ := hval c' hc'K hc'0
  rw [monotone_sum, monotone_sum, map_mul, map_mul, map_mul, map_mul, hWJ, hWJ, mul_one, mul_one,
    map_pow, map_pow, hwa, hwa'] at heq
  simp only [uniformizerMonomial, map_prod, map_pow] at heq
  have hv : ∀ j, w (x j) ≠ 0 := fun j => (w.ne_zero_iff).2 (hsh.1.1 j)
  have hg : w (γ : Ω) ≠ 0 := (w.ne_zero_iff).2 (by simpa using hγ)
  have hg' : w (γ' : Ω) ≠ 0 := (w.ne_zero_iff).2 (by simpa using hγ')
  let e : Fin r → ℤ := fun j => ((I (Sum.inl j) : ℕ) : ℤ) - ((I' (Sum.inl j) : ℕ) : ℤ) +
    p * (a j - a' j)
  have hterm : ∀ j, w (x j) ^ e j = w (x j) ^ (I (Sum.inl j) : ℕ) * (w (x j) ^ a j) ^ p /
      (w (x j) ^ (I' (Sum.inl j) : ℕ) * (w (x j) ^ a' j) ^ p) := by
    intro j
    exact valuation_zpow_eq _ (hv j) _ _ _ _ _
  have hprod : ∏ j, w (x j) ^ e j = w ((γ' ^ p / γ ^ p : C) : Ω) := by
    rw [Finset.prod_congr rfl (fun j _ => hterm j), Finset.prod_div_distrib,
      Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
    have hA' : (∏ j, w (x j) ^ (I' (Sum.inl j) : ℕ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hv j)
    have hB' : (∏ j, w (x j) ^ a' j) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hv j)
    have hcast : ((γ' ^ p / γ ^ p : C) : Ω) = (γ' : Ω) ^ p / (γ : Ω) ^ p := by simp
    rw [hcast, map_div₀, map_pow, map_pow,
      div_eq_div_iff (mul_ne_zero hA' (pow_ne_zero _ hB')) (pow_ne_zero _ hg)]
    calc (∏ j, w (x j) ^ (I (Sum.inl j) : ℕ)) * (∏ j, w (x j) ^ a j) ^ p * w (γ : Ω) ^ p
        = (∏ j, w (x j) ^ (I (Sum.inl j) : ℕ)) * (w (γ : Ω) * ∏ j, w (x j) ^ a j) ^ p := by ring
      _ = (∏ j, w (x j) ^ (I' (Sum.inl j) : ℕ)) * (w (γ' : Ω) * ∏ j, w (x j) ^ a' j) ^ p := heq
      _ = _ := by ring
  have hγ0 : (γ' ^ p / γ ^ p : C) ≠ 0 := div_ne_zero (pow_ne_zero _ hγ') (pow_ne_zero _ hγ)
  have he0 := hsh.1.2 e _ hγ0 hprod
  have hei : e i = 0 := by rw [he0]; rfl
  have := int_eq_of_dvd_of_lt (I (Sum.inl i)).2 (I' (Sum.inl i)).2 hei
  exact Fin.ext this

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm
