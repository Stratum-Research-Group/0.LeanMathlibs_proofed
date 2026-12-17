import Desingularization.LogResolution.ResolutionOverIntegers.BlowupFlatBaseChange.LengthQuotientChains

namespace Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation

variable {K : Type*} [Field K] (C : Subring K) [IsNoetherianRing C]
variable {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)

def subringValuationLEIdeal (hv : ∀ c : C, v (c : K) ≤ 1) (γ : Γ₀) : Ideal C where
  carrier := {c | v (c : K) ≤ γ}
  add_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq, Subring.coe_add] at *
    exact v.map_add_le ha hb
  zero_mem' := by simp
  smul_mem' := by
    intro a b hb
    simp only [Set.mem_ofPred_eq, smul_eq_mul, Subring.coe_mul, map_mul] at *
    calc v a * v b ≤ 1 * γ := mul_le_mul' (hv a) hb
      _ = γ := one_mul γ

variable {C v}

theorem mem_subringValuationLEIdeal_iff (hv : ∀ c : C, v (c : K) ≤ 1) {γ : Γ₀} {c : C} :
    c ∈ subringValuationLEIdeal C v hv γ ↔ v (c : K) ≤ γ := Iff.rfl

theorem subringValuationLEIdeal_lt_of_lt (hv : ∀ c : C, v (c : K) ≤ 1) {γ γ' : Γ₀} (h : γ < γ') (c : C)
    (hc : v (c : K) = γ') : subringValuationLEIdeal C v hv γ < subringValuationLEIdeal C v hv γ' := by
  refine lt_of_le_of_ne (fun a ha => le_trans ((mem_subringValuationLEIdeal_iff hv).mp ha) h.le) ?_
  intro heq
  have : c ∈ subringValuationLEIdeal C v hv γ' := (mem_subringValuationLEIdeal_iff hv).mpr hc.le
  rw [← heq, mem_subringValuationLEIdeal_iff, hc] at this
  exact absurd h (not_lt.mpr this)

theorem succ_le_length_quotient_span_of_mul_lt_valuation_chain (hdim : ∀ q : Ideal C, q.IsPrime → q ≠ ⊥ → q.IsMaximal)
    (hv : ∀ c : C, v (c : K) ≤ 1) (x : C) (hx : x ≠ 0) (r : ℕ) (c : ℕ → C)
    (hc : ∀ i < r, v (c i : K) < v (c (i + 1) : K)) (hlast : v (x : K) * v (c r : K) < v (c 0 : K)) :
    ((r + 1 : ℕ) : ℕ∞) ≤ Module.length C (C ⧸ Ideal.span {x}) := by
  have hmon : ∀ i ≤ r, v (c 0 : K) ≤ v (c i : K) := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact (ih (by omega)).trans (hc k (by omega)).le
  have hcr : (c r : K) ≠ 0 := by
    intro h0
    have h1 := hmon r le_rfl
    rw [h0, map_zero] at h1 hlast
    rw [mul_zero] at hlast
    exact absurd (le_antisymm h1 (zero_le)) (ne_of_gt hlast)
  let γ : ℕ → Γ₀ := fun i => Nat.casesOn i (v (x : K) * v (c r : K)) (fun k => v (c k : K))
  let N : ℕ → Ideal C := fun i => subringValuationLEIdeal C v hv (γ i)
  let J := subringValuationLEIdeal C v hv (v (c r : K))
  have hJ : J ≠ ⊥ := by
    intro h
    have : c r ∈ J := (mem_subringValuationLEIdeal_iff hv).mpr le_rfl
    rw [h, Ideal.mem_bot] at this
    exact hcr (by rw [this]; rfl)
  refine Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation.succ_le_length_quotient_span_of_ideal_chain x hx J (length_quotient_ne_top_of_ne_bot hdim hJ) r N ?_ ?_ le_rfl
  · intro i hi
    cases i with
    | zero => exact subringValuationLEIdeal_lt_of_lt hv hlast (c 0) rfl
    | succ k => exact subringValuationLEIdeal_lt_of_lt hv (hc k (by omega)) (c (k + 1)) rfl
  · refine Ideal.mul_le.mpr fun a ha b hb => ?_
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    change v ((t * x * b : C) : K) ≤ v (x : K) * v (c r : K)
    simp only [Subring.coe_mul, map_mul]
    calc v (t : K) * v (x : K) * v (b : K) ≤ 1 * v (x : K) * v (c r : K) :=
          mul_le_mul' (mul_le_mul' (hv t) le_rfl) ((mem_subringValuationLEIdeal_iff hv).mp hb)
      _ = v (x : K) * v (c r : K) := by rw [one_mul]

theorem succ_le_length_quotient_span_of_lt_valuation_chain (hdim : ∀ q : Ideal C, q.IsPrime → q ≠ ⊥ → q.IsMaximal)
    (hfrac : ∀ z : K, ∃ a b : C, b ≠ 0 ∧ z * b = a)
    (hv : ∀ c : C, v (c : K) ≤ 1) (x : C) (hx : x ≠ 0) (r : ℕ) (w : ℕ → K)
    (hw : ∀ i ≤ r, v (w i) ≤ 1) (hinc : ∀ i < r, v (w i) < v (w (i + 1))) (h0 : v (x : K) < v (w 0)) :
    ((r + 1 : ℕ) : ℕ∞) ≤ Module.length C (C ⧸ Ideal.span {x}) := by
  have hden : ∀ n : ℕ, ∃ d : C, d ≠ 0 ∧ ∀ i ≤ n, ∃ e : C, (d : K) * w i = e := by
    intro n
    induction n with
    | zero =>
      obtain ⟨a, b, hb, hab⟩ := hfrac (w 0)
      refine ⟨b, hb, fun i hi => ⟨a, ?_⟩⟩
      rw [Nat.le_zero.mp hi, mul_comm, hab]
    | succ n ih =>
      obtain ⟨d, hd, he⟩ := ih
      obtain ⟨a, b, hb, hab⟩ := hfrac (w (n + 1))
      refine ⟨d * b, mul_ne_zero hd hb, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · obtain ⟨e, he⟩ := he i (by omega)
        refine ⟨e * b, ?_⟩
        rw [Subring.coe_mul, Subring.coe_mul, ← he]; ring
      · have : i = n + 1 := by omega
        subst this
        refine ⟨d * a, ?_⟩
        rw [Subring.coe_mul, Subring.coe_mul, ← hab]; ring
  obtain ⟨d, hd, he⟩ := hden r
  choose e he using he
  let c : ℕ → C := fun i => if h : i ≤ r then e i h else 0
  have hc : ∀ i ≤ r, v (c i : K) = v (d : K) * v (w i) := by
    intro i hi
    simp only [c, dif_pos hi, ← he i hi, map_mul]
  have hvd : 0 < v (d : K) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]
    exact fun h => hd (Subtype.ext h)
  refine succ_le_length_quotient_span_of_mul_lt_valuation_chain hdim hv x hx r c ?_ ?_
  · intro i hi
    rw [hc i hi.le, hc (i + 1) hi]
    exact mul_lt_mul_of_pos_left (hinc i hi) hvd
  · rw [hc r le_rfl, hc 0 (Nat.zero_le _)]
    calc v (x : K) * (v (d : K) * v (w r)) ≤ v (x : K) * (v (d : K) * 1) :=
          mul_le_mul' le_rfl (mul_le_mul' le_rfl (hw r le_rfl))
      _ = v (d : K) * v (x : K) := by rw [mul_one, mul_comm]
      _ < v (d : K) * v (w 0) := mul_lt_mul_of_pos_left h0 hvd

theorem isDiscreteValuationRing_of_subring_le (hdim : ∀ q : Ideal C, q.IsPrime → q ≠ ⊥ → q.IsMaximal)
    (hfrac : ∀ z : K, ∃ a b : C, b ≠ 0 ∧ z * b = a)
    (V : ValuationSubring K) (hCV : ∀ c : C, (c : K) ∈ V)
    (hy : ∃ y : K, y ≠ 0 ∧ V.valuation y < 1) : IsDiscreteValuationRing V := by
  set v := V.valuation with hvdef
  have hv : ∀ c : C, v (c : K) ≤ 1 := fun c => (V.valuation_le_one_iff _).mpr (hCV c)
  have hnum : ∀ z : K, z ≠ 0 → ∃ a : C, a ≠ 0 ∧ v (a : K) ≤ v z := by
    intro z hz
    obtain ⟨a, b, hb, hab⟩ := hfrac z
    have hb' : (b : K) ≠ 0 := fun h => hb (Subtype.ext h)
    refine ⟨a, fun ha => ?_, ?_⟩
    · rw [ha] at hab
      exact mul_ne_zero hz hb' (by simpa using hab)
    · rw [← hab, map_mul]
      calc v z * v (b : K) ≤ v z * 1 := mul_le_mul' le_rfl (hv b)
        _ = v z := mul_one _
  have hlen : ∀ a : C, a ≠ 0 → ∃ L : ℕ, Module.length C (C ⧸ Ideal.span {a}) = L := by
    intro a ha
    have hne : Ideal.span {a} ≠ ⊥ := by simpa using ha
    obtain ⟨L, hL⟩ := ENat.ne_top_iff_exists.mp (length_quotient_ne_top_of_ne_bot hdim hne)
    exact ⟨L, hL.symm⟩
  obtain ⟨y, hy0, hy1⟩ := hy
  have hvy0 : 0 < v y := by rw [zero_lt_iff, Valuation.ne_zero_iff]; exact hy0
  obtain ⟨a0, ha0, hva0⟩ := hnum y hy0
  have hva0pos : 0 < v (a0 : K) := by
    rw [zero_lt_iff, Valuation.ne_zero_iff]; exact fun h => ha0 (Subtype.ext h)
  have hx0 : a0 * a0 ≠ 0 := mul_ne_zero ha0 ha0
  have hvx0 : v ((a0 * a0 : C) : K) < v y := by
    calc v ((a0 * a0 : C) : K) = v (a0 : K) * v (a0 : K) := by rw [Subring.coe_mul, map_mul]
      _ < 1 * v (a0 : K) := mul_lt_mul_of_pos_right (lt_of_le_of_lt hva0 hy1) hva0pos
      _ = v (a0 : K) := one_mul _
      _ ≤ v y := hva0
  obtain ⟨L, hL⟩ := hlen _ hx0
  let T : Set _ := {γ | ∃ w : K, v w = γ ∧ v y ≤ γ ∧ γ < 1}
  have hT : T.Finite := by
    by_contra hinf
    obtain ⟨F, hFT, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf (L + 1)
    let f := F.orderEmbOfFin hFc
    have hfT : ∀ i, f i ∈ T := fun i => hFT (F.orderEmbOfFin_mem hFc i)
    choose w hw using hfT
    let w' : ℕ → K := fun i => if h : i < L + 1 then w ⟨i, h⟩ else 0
    have hw' : ∀ i (h : i < L + 1), v (w' i) = f ⟨i, h⟩ := by
      intro i h; simp only [w', dif_pos h]; exact (hw _).1
    have := succ_le_length_quotient_span_of_lt_valuation_chain hdim hfrac hv _ hx0 L w' ?_ ?_ ?_
    · rw [hL] at this
      have : L + 1 ≤ L := by exact_mod_cast this
      omega
    · intro i hi; rw [hw' i (by omega)]; exact (hw _).2.2.le
    · intro i hi
      rw [hw' i (by omega), hw' (i + 1) (by omega)]
      exact f.strictMono (by simp [Fin.lt_def])
    · rw [hw' 0 (by omega)]; exact lt_of_lt_of_le hvx0 (hw _).2.1
  have hyT : v y ∈ T := ⟨y, rfl, le_rfl, hy1⟩
  obtain ⟨γm, hγmT, hγmax⟩ := Set.exists_max_image T id hT ⟨_, hyT⟩
  obtain ⟨ϖ, hϖγ, hyϖ, hϖ1⟩ := hγmT
  have hmax : ∀ w : K, v w < 1 → v w ≤ v ϖ := by
    intro w hw
    rw [hϖγ]
    by_cases h : v y ≤ v w
    · exact hγmax _ ⟨w, rfl, h, hw⟩
    · exact (le_of_lt (not_le.mp h)).trans hyϖ
  have hϖpos : 0 < v ϖ := by rw [hϖγ]; exact lt_of_lt_of_le hvy0 hyϖ
  have hϖ1' : v ϖ < 1 := by rw [hϖγ]; exact hϖ1
  have hfin : ∀ z : K, z ≠ 0 → ∃ n : ℕ, ¬ v z ≤ v ϖ ^ (n + 1) := by
    intro z hz
    by_contra hall
    push Not at hall
    obtain ⟨a, ha, hva⟩ := hnum z hz
    obtain ⟨La, hLa⟩ := hlen a ha
    have := succ_le_length_quotient_span_of_lt_valuation_chain hdim hfrac hv a ha La (fun i => ϖ ^ (La + 1 - i)) ?_ ?_ ?_
    · rw [hLa] at this
      have : La + 1 ≤ La := by exact_mod_cast this
      omega
    · intro i _; rw [map_pow]; exact pow_le_one₀ zero_le hϖ1'.le
    · intro i hi
      simp only [map_pow]
      exact pow_lt_pow_right_of_lt_one₀ hϖpos hϖ1' (by omega)
    · simp only [map_pow, Nat.sub_zero]
      calc v (a : K) ≤ v z := hva
        _ ≤ v ϖ ^ (La + 1 + 1) := hall (La + 1)
        _ < v ϖ ^ (La + 1) := pow_lt_pow_right_of_lt_one₀ hϖpos hϖ1' (by omega)
  have hϖV : ϖ ∈ V := (V.valuation_le_one_iff _).mp hϖ1'.le
  let p : V := ⟨ϖ, hϖV⟩
  have hvunit : ∀ u : V, IsUnit u ↔ v (u : K) = 1 := fun u => V.valuation_eq_one_iff u
  have hϖ0 : ϖ ≠ 0 := by rintro rfl; simp at hϖpos
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨p, ⟨?_, ?_⟩, ?_⟩
  · rw [hvunit]; exact ne_of_lt hϖ1'
  · intro a b hab
    by_contra hne
    push Not at hne
    have ha : v (a : K) < 1 :=
      lt_of_le_of_ne (V.valuation_le_one a) (fun h => hne.1 ((hvunit a).mpr h))
    have hb : v (b : K) < 1 :=
      lt_of_le_of_ne (V.valuation_le_one b) (fun h => hne.2 ((hvunit b).mpr h))
    have h1 : v ϖ = v (a : K) * v (b : K) := by
      rw [show ϖ = (p : K) from rfl, hab, MulMemClass.coe_mul, map_mul]
    have h2 : v ϖ ≤ v ϖ * v ϖ := by
      rw [h1]
      calc v (a : K) * v (b : K) ≤ v ϖ * v ϖ := mul_le_mul' (hmax _ ha) (hmax _ hb)
        _ = (v (a : K) * v (b : K)) * (v (a : K) * v (b : K)) := by rw [h1]
    have h3 : v ϖ * v ϖ < v ϖ := by
      calc v ϖ * v ϖ < 1 * v ϖ := mul_lt_mul_of_pos_right hϖ1' hϖpos
        _ = v ϖ := one_mul _
    exact absurd (lt_of_le_of_lt h2 h3) (lt_irrefl _)
  · intro x hx
    have hxK : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    classical
    obtain ⟨n, hn, hmin⟩ : ∃ n, ¬ v (x : K) ≤ v ϖ ^ (n + 1) ∧ ∀ m < n, v (x : K) ≤ v ϖ ^ (m + 1) :=
      ⟨Nat.find (hfin x hxK), Nat.find_spec (hfin x hxK),
        fun m hm => not_not.mp (Nat.find_min (hfin x hxK) hm)⟩
    have hn' : v (x : K) ≤ v ϖ ^ n := by
      cases n with
      | zero => rw [pow_zero]; exact V.valuation_le_one x
      | succ k => exact hmin k (by omega)
    have hϖn : (ϖ ^ n : K) ≠ 0 := pow_ne_zero _ hϖ0
    have hx_eq : (x : K) = ((x : K) / ϖ ^ n) * ϖ ^ n := (div_mul_cancel₀ _ hϖn).symm
    have hu : v ((x : K) / ϖ ^ n) ≤ 1 := by
      by_contra hgt
      push Not at hgt
      have : v ϖ ^ n < v (x : K) := by
        rw [hx_eq, map_mul, map_pow]
        calc v ϖ ^ n = 1 * v ϖ ^ n := (one_mul _).symm
          _ < v ((x : K) / ϖ ^ n) * v ϖ ^ n :=
            mul_lt_mul_of_pos_right hgt (pow_pos hϖpos n)
      exact absurd hn' (not_le.mpr this)
    let u : V := ⟨(x : K) / ϖ ^ n, (V.valuation_le_one_iff _).mp hu⟩
    have hu1 : v (u : K) = 1 := by
      by_contra hne
      have hlt : v (u : K) < 1 := lt_of_le_of_ne hu hne
      apply hn
      rw [hx_eq, map_mul, map_pow, pow_succ']
      exact mul_le_mul' (hmax _ hlt) le_rfl
    refine ⟨n, ((hvunit u).mpr hu1).unit, ?_⟩
    apply Subtype.ext
    simp only [IsUnit.unit_spec, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    change ϖ ^ n * ((x : K) / ϖ ^ n) = x
    field_simp

end Desingularization.LogResolution.ExistenceOfResolution.IntegralOverIdealValuation
