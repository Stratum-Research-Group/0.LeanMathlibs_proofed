import LargeCharacteristic.WeightedCentre

noncomputable section

namespace LargeCharacteristic

open MvPowerSeries
open scoped ENNReal NNReal

variable {σ k : Type*} [Fintype σ] [Field k]

theorem centreIdeal_prod_X_pow (b : σ →₀ ℕ) :
    (∏ s, (X s : MvPowerSeries σ k) ^ b s) = monomial b 1 := by
  classical
  have h : ∀ t : Finset σ, ∏ s ∈ t, (X s : MvPowerSeries σ k) ^ b s =
      monomial (∑ s ∈ t, Finsupp.single s (b s)) 1 := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial,
        one_mul]
  rw [h, Finsupp.univ_sum_single]

theorem centreIdeal_mem_span_monomial_iff {U : Set (σ →₀ ℕ)}
    (hU : ∀ b c, b ∈ U → b ≤ c → c ∈ U) (f : MvPowerSeries σ k) :
    f ∈ Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) '' U) ↔
      ∀ b, coeff b f ≠ 0 → b ∈ U := by
  classical
  constructor
  · intro hf
    let J : Ideal (MvPowerSeries σ k) :=
      { carrier := {f | ∀ b, coeff b f ≠ 0 → b ∈ U}
        add_mem' := by
          intro f g hf hg b hb
          by_contra hbU
          apply hb
          rw [map_add, not_imp_comm.1 (hf b) hbU, not_imp_comm.1 (hg b) hbU, add_zero]
        zero_mem' := by
          intro b hb
          simp at hb
        smul_mem' := by
          intro h f hf n hn
          rw [smul_eq_mul, coeff_mul] at hn
          obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
          have h2 : coeff p.2 f ≠ 0 := right_ne_zero_of_mul hne
          rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
          exact hU _ _ (hf _ h2) (hp ▸ le_add_self) }
    have hle : Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) '' U) ≤ J := by
      rw [Ideal.span_le]
      rintro _ ⟨b, hb, rfl⟩ c hc
      rw [coeff_monomial] at hc
      split_ifs at hc with h
      · exact h ▸ hb
      · exact absurd rfl hc
    exact hle hf
  · intro hf
    let S : Set (σ →₀ ℕ) := {b | Minimal (· ∈ U) b}
    have hSfin : S.Finite := WellQuasiOrderedLE.finite_of_isAntichain (by
      intro x hx y hy hxy hle
      exact hxy (le_antisymm hle (hy.2 hx.1 hle)))
    have hex : ∀ n ∈ U, ∃ b ∈ S, b ≤ n := fun n hn => by
      obtain ⟨b, hbn, hb⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hn
      exact ⟨b, hb, hbn⟩
    let sel : (σ →₀ ℕ) → (σ →₀ ℕ) := fun n =>
      if h : n ∈ U then Classical.choose (hex n h) else 0
    have hsel : ∀ n ∈ U, sel n ∈ S ∧ sel n ≤ n := fun n hn => by
      simp only [sel, dif_pos hn]
      exact Classical.choose_spec (hex n hn)
    let h : (σ →₀ ℕ) → MvPowerSeries σ k := fun b m =>
      if sel (m + b) = b then coeff (m + b) f else 0
    have hcoeff : ∀ b m, coeff m (h b) = if sel (m + b) = b then coeff (m + b) f else 0 :=
      fun _ _ => rfl
    have key : f = ∑ b ∈ hSfin.toFinset, monomial b (1 : k) * h b := by
      ext n
      rw [map_sum]
      simp_rw [coeff_monomial_mul, one_mul, hcoeff]
      by_cases hn : n ∈ U
      · obtain ⟨hs, hle⟩ := hsel n hn
        rw [Finset.sum_eq_single (sel n)]
        · rw [if_pos hle, tsub_add_cancel_of_le hle, if_pos rfl]
        · intro b _ hb
          split_ifs with h1 h2
          · rw [tsub_add_cancel_of_le h1] at h2
            exact absurd h2.symm hb
          · rfl
          · rfl
        · intro h'
          exact absurd (hSfin.mem_toFinset.2 hs) h'
      · have hf0 : coeff n f = 0 := by
          by_contra h0
          exact hn (hf n h0)
        rw [hf0]
        refine (Finset.sum_eq_zero fun b _ => ?_).symm
        split_ifs with h1 h2
        · rw [tsub_add_cancel_of_le h1, hf0]
        · rfl
        · rfl
    rw [key]
    exact Ideal.sum_mem _ fun b hb =>
      Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨b, (hSfin.mem_toFinset.1 hb).1, rfl⟩)

private def centreIdealOrderIdeal (d : ℕ) : Ideal (MvPowerSeries σ k) where
  carrier := {g | (d : ℕ∞) ≤ MvPowerSeries.order g}
  add_mem' {f g} hf hg := (le_min hf hg).trans min_order_le_add
  zero_mem' := by simp
  smul_mem' c g hg := hg.trans (le_add_self.trans le_order_mul)

private theorem centreIdeal_pow_le_orderIdeal (d : ℕ) :
    seriesMaximalIdeal σ k ^ d ≤ centreIdealOrderIdeal d := by
  induction d with
  | zero => simp [centreIdealOrderIdeal]
  | succ d ih =>
    rw [pow_succ, Ideal.mul_le]
    intro r hr s hs
    have h1 : (1 : ℕ∞) ≤ MvPowerSeries.order s := by
      refine MvPowerSeries.nat_le_order fun b hb => ?_
      have hb0 : b = 0 := by
        rw [← Finsupp.degree_eq_zero_iff]
        omega
      rw [hb0, coeff_zero_eq_constantCoeff_apply]
      exact mem_seriesMaximalIdeal.1 hs
    have h2 : (d : ℕ∞) ≤ MvPowerSeries.order r := ih hr
    show ((d + 1 : ℕ) : ℕ∞) ≤ MvPowerSeries.order (r * s)
    push_cast
    exact (add_le_add h2 h1).trans le_order_mul

theorem le_seriesOrder_iff_mem_pow (g : MvPowerSeries σ k) (d : ℕ) :
    (d : ℕ∞) ≤ seriesOrder g ↔ g ∈ seriesMaximalIdeal σ k ^ d := by
  classical
  constructor
  · intro h
    have hU : ∀ b c : σ →₀ ℕ, b ∈ {b : σ →₀ ℕ | d ≤ b.degree} → b ≤ c →
        c ∈ {b : σ →₀ ℕ | d ≤ b.degree} := fun b c hb hbc =>
      le_trans hb (Finsupp.degree_mono hbc)
    have hg : g ∈ Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) ''
        {b : σ →₀ ℕ | d ≤ b.degree}) := by
      refine (centreIdeal_mem_span_monomial_iff hU g).2 fun b hb => ?_
      by_contra hlt
      have hlt' : b.degree < d := not_le.1 hlt
      exact hb (coeff_of_lt_order (lt_of_lt_of_le (by exact_mod_cast hlt') h))
    refine (Ideal.span_le.2 ?_) hg
    rintro _ ⟨b, hb, rfl⟩
    show (monomial b (1 : k) : MvPowerSeries σ k) ∈ _
    rw [← centreIdeal_prod_X_pow]
    refine Ideal.pow_le_pow_right hb ?_
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun s _ =>
      Ideal.pow_mem_pow (X_mem_seriesMaximalIdeal s) _
  · exact fun h => centreIdeal_pow_le_orderIdeal d h

namespace Centre

variable (C : Centre σ k)

theorem mem_ideal_iff {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k}
    (hφ : ∀ s, φ (C.Y s) = X s) (a : ℝ) (g : MvPowerSeries σ k) :
    g ∈ C.ideal a ↔ ∀ b : σ →₀ ℕ, coeff b (φ g) ≠ 0 → a ≤ exponentWeight C.w b := by
  have hU : ∀ b c : σ →₀ ℕ, b ∈ {b | a ≤ exponentWeight C.w b} → b ≤ c →
      c ∈ {b | a ≤ exponentWeight C.w b} := fun b c hb hbc =>
    le_trans hb (Finset.sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hbc s) (C.nonneg s))
  have hmono : ∀ b, φ (familyMonomial C.Y b) = monomial b 1 := fun b => by
    simp only [familyMonomial, map_prod, map_pow, hφ, centreIdeal_prod_X_pow]
  have hmap : Ideal.map φ (C.ideal a) =
      Ideal.span ((fun b => (monomial b (1 : k) : MvPowerSeries σ k)) ''
        {b | a ≤ exponentWeight C.w b}) := by
    rw [Centre.ideal, Ideal.map_span]
    congr 1
    ext x
    constructor
    · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b, hb, (hmono b).symm⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨_, ⟨b, hb, rfl⟩, hmono b⟩
  have hiff : g ∈ C.ideal a ↔ φ g ∈ Ideal.map φ (C.ideal a) := by
    constructor
    · exact Ideal.mem_map_of_mem _
    · intro hg
      have := Ideal.comap_map_of_bijective φ φ.bijective (I := C.ideal a)
      rw [← this]
      exact hg
  rw [hiff, hmap, centreIdeal_mem_span_monomial_iff hU]
  rfl

theorem value_eq_iInf {φ : MvPowerSeries σ k ≃ₐ[k] MvPowerSeries σ k}
    (hφ : ∀ s, φ (C.Y s) = X s) (g : MvPowerSeries σ k) :
    C.value g = ⨅ (b : σ →₀ ℕ) (_ : coeff b (φ g) ≠ 0), ENNReal.ofReal (exponentWeight C.w b) := by
  have hw : ∀ b : σ →₀ ℕ, 0 ≤ exponentWeight C.w b := fun b =>
    Finset.sum_nonneg fun s _ => mul_nonneg (Nat.cast_nonneg _) (C.nonneg s)
  apply le_antisymm
  · refine iSup₂_le fun a ha => le_iInf₂ fun b hb => ?_
    have hab := (C.mem_ideal_iff hφ a g).1 ha b hb
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hab
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr => C.le_value ?_
    refine (C.mem_ideal_iff hφ r g).2 fun b hb => ?_
    have h1 : (r : ℝ≥0∞) ≤ ENNReal.ofReal (exponentWeight C.w b) :=
      hr.le.trans (iInf₂_le b hb)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (hw b)] at h1
    exact h1

end Centre

end LargeCharacteristic

end
