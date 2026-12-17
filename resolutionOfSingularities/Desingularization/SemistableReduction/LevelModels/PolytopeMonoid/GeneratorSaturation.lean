import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.ValuationOrder
import Desingularization.SemistableReduction.LevelModels.PolytopeMonoid.WeylIndexedCone

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

theorem generatedByIntegralConstantsAnd_mono {k : Type u} [Field k] {vk : Valuation k NNReal} {r : ℕ} {S T : Finset (k × (Fin r → ℤ))} (h : S ⊆ T)
    {q : k × (Fin r → ℤ)} (hq : GeneratedByIntegralConstantsAnd vk S q) : GeneratedByIntegralConstantsAnd vk T q := by
  classical
  obtain ⟨n, c, hc, h1, h2⟩ := hq
  refine ⟨fun p => if p ∈ S then n p else 0, c, hc, ?_, ?_⟩
  · rw [h1, ← Finset.prod_subset h (fun p _ hp => by simp [hp])]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by simp [hp]
  · rw [h2, ← Finset.sum_subset h (fun p _ hp => by simp [hp])]
    exact Finset.sum_congr rfl fun p hp => by simp [hp]

theorem saturationOfGeneratorsIsPolytopeMonoid : SaturationOfGeneratorsIsPolytopeMonoid.{u} := by
  intro k _ _ vk _ r m t S S' hm hS hgen hS' hno
  classical
  set T := S ∪ S' with hTdef
  have hT0 : ∀ s ∈ T, s.1 ≠ 0 := fun s hs => (Finset.mem_union.1 hs).elim (fun h => (hS s h).2) (hS' s)
  have hϖ0 : DiscretelyValuedBaseSubfield.ϖ₀ vk ≠ 0 := DiscretelyValuedBaseSubfield.ne (vk := vk)
  let vec : k × (Fin r → ℤ) → Fin (r + 1) → ℚ := fun q => Fin.cons (order vk q.1) (fun i => (q.2 i : ℚ))
  let gf : Option T → Fin (r + 1) → ℚ := fun o => o.elim (Fin.cons (1 : ℚ) 0) (fun s => vec s.1)
  obtain ⟨U, hU⟩ := weyl_indexed_cone gf
  have hdot : ∀ (u : Fin (r + 1) → ℚ) (q : k × (Fin r → ℤ)),
      ∑ i, u i * vec q i = u 0 * order vk q.1 + ∑ i : Fin r, u i.succ * (q.2 i : ℚ) := by
    intro u q; simp [vec, Fin.sum_univ_succ]
  have hsat : ∀ q : k × (Fin r → ℤ), q.1 ≠ 0 →
      ((∃ n, 0 < n ∧ GeneratedByIntegralConstantsAnd vk T (q.1 ^ n, n • q.2)) ↔ ∀ u ∈ U, 0 ≤ ∑ i, u i * vec q i) := by
    intro q hq0
    rw [← hU]
    constructor
    · rintro ⟨n, hn, n', c, hc, h1, h2⟩
      dsimp only at h1 h2
      have hc0 : c ≠ 0 := by
        rintro rfl; rw [zero_mul] at h1; exact pow_ne_zero n hq0 h1
      have hnq : (0 : ℚ) < n := by exact_mod_cast hn
      have hord : (n : ℚ) * order vk q.1 = order vk c + ∑ s ∈ T, (n' s : ℚ) * order vk s.1 := by
        rw [← order_pow hq0, h1, order_mul hc0 (Finset.prod_ne_zero_iff.2 fun s hs => pow_ne_zero _ (hT0 s hs)),
          order_prod _ _ (fun s hs => pow_ne_zero _ (hT0 s hs))]
        congr 1
        exact Finset.sum_congr rfl fun s hs => order_pow (hT0 s hs) _
      refine ⟨fun o => o.elim (order vk c / n) (fun s => (n' s.1 : ℚ) / n), fun o => ?_, ?_⟩
      · cases o with
        | none => exact div_nonneg ((valuation_le_one_iff_order_nonneg hc0).1 hc) hnq.le
        | some s => exact div_nonneg (Nat.cast_nonneg _) hnq.le
      · rw [Fintype.sum_option]
        funext j
        refine Fin.cases ?_ (fun i => ?_) j
        · simp only [gf, vec, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul, mul_one]
          rw [Finset.sum_coe_sort T (fun s => (n' s : ℚ) / n * order vk s.1)]
          have hs : ∑ s ∈ T, (n' s : ℚ) / n * order vk s.1 = (∑ s ∈ T, (n' s : ℚ) * order vk s.1) / n := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
          rw [hs, ← add_div, div_eq_iff hnq.ne']
          linarith [hord]
        · have hi := congrFun h2 i
          simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hi
          simp only [gf, vec, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
            Pi.zero_apply, mul_zero, zero_add]
          rw [Finset.sum_coe_sort T (fun s => (n' s : ℚ) / n * (s.2 i : ℚ))]
          have hi' : (n : ℚ) * (q.2 i : ℚ) = ∑ s ∈ T, (n' s : ℚ) * (s.2 i : ℚ) := by
            simp only [nsmul_eq_mul] at hi; exact_mod_cast hi
          have hs : ∑ s ∈ T, (n' s : ℚ) / n * (s.2 i : ℚ) = (∑ s ∈ T, (n' s : ℚ) * (s.2 i : ℚ)) / n := by
            rw [Finset.sum_div]; exact Finset.sum_congr rfl fun s _ => by ring
          rw [hs, div_eq_iff hnq.ne']
          linarith [hi']
    · rintro ⟨l, hl, hx⟩
      obtain ⟨D, hD, μ, hμ⟩ := exists_nat_mul_eq_of_nonneg l hl
      let nn : k × (Fin r → ℤ) → ℕ := fun p => if h : p ∈ T then μ (some ⟨p, h⟩) else 0
      have hnn : ∀ s : T, nn s.1 = μ (some s) := fun s => dif_pos s.2
      have hP0 : ∏ p ∈ T, p.1 ^ nn p ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (hT0 p hp)
      have hDq : (0 : ℚ) < D := by exact_mod_cast hD
      have h0 := congrFun hx 0
      rw [Fintype.sum_option] at h0
      simp only [gf, vec, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul,
        mul_one] at h0
      refine ⟨D, hD, nn, q.1 ^ D / ∏ p ∈ T, p.1 ^ nn p, ?_, ?_, ?_⟩
      · have hc0 : q.1 ^ D / ∏ p ∈ T, p.1 ^ nn p ≠ 0 := div_ne_zero (pow_ne_zero _ hq0) hP0
        rw [valuation_le_one_iff_order_nonneg hc0, div_eq_mul_inv, order_mul (pow_ne_zero _ hq0) (inv_ne_zero hP0), order_inv hP0, order_pow hq0,
          order_prod _ _ (fun p hp => pow_ne_zero _ (hT0 p hp))]
        have e : ∑ p ∈ T, order vk (p.1 ^ nn p) = ∑ s : T, (μ (some s) : ℚ) * order vk s.1.1 := by
          rw [← Finset.sum_coe_sort T]
          exact Finset.sum_congr rfl fun s _ => by rw [order_pow (hT0 s.1 s.2), hnn]
        rw [e]
        have e2 : ∑ s : T, (μ (some s) : ℚ) * order vk s.1.1 = D * ∑ s : T, l (some s) * order vk s.1.1 := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by rw [hμ]; ring
        rw [e2, ← h0]
        have := hμ none
        nlinarith [hl none]
      · dsimp only
        rw [div_mul_cancel₀ _ hP0]
      · funext i
        have hi := congrFun hx i.succ
        rw [Fintype.sum_option] at hi
        simp only [gf, vec, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Fin.cons_succ, smul_eq_mul,
          Pi.zero_apply, mul_zero, zero_add] at hi
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
        have key : ((D : ℤ) * q.2 i : ℤ) = ∑ p ∈ T, (nn p : ℤ) * p.2 i := by
          have e : ∑ p ∈ T, ((nn p : ℤ) * p.2 i : ℤ) = ∑ s : T, ((μ (some s) : ℤ) * s.1.2 i : ℤ) := by
            rw [← Finset.sum_coe_sort T]
            exact Finset.sum_congr rfl fun s _ => by rw [hnn]
          rw [e]
          have : ((∑ s : T, ((μ (some s) : ℤ) * s.1.2 i : ℤ) : ℤ) : ℚ) = (((D : ℤ) * q.2 i : ℤ) : ℚ) := by
            push_cast
            rw [← hi, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => by rw [hμ]; ring
          exact_mod_cast this.symm
        simp only [nsmul_eq_mul]
        exact key
  have hexp : ∀ a : Fin r → ℤ, ∃ c : k, c ≠ 0 ∧ GeneratedByIntegralConstantsAnd vk T (c, a) := by
    intro a
    obtain ⟨c, hc0, -, hc⟩ := exists_const_mul_mem_polytopeMonoid (vk := vk) t ((1 : k), a)
    rw [mul_one] at hc
    exact ⟨c, hc0, generatedByIntegralConstantsAnd_mono Finset.subset_union_left (hgen _ hc)⟩
  have hu0 : ∀ u ∈ U, 0 ≤ u 0 := by
    intro u hu
    have h := (hU (Fin.cons (1 : ℚ) 0)).1 ⟨fun o => if o = none then 1 else 0, fun o => by dsimp only; split_ifs <;> norm_num, by
      rw [Fintype.sum_option]; simp [gf]⟩ u hu
    simpa [Fin.sum_univ_succ] using h
  have hsat1 : ∀ u ∈ U, ∀ c : k, c ≠ 0 → ∀ a : Fin r → ℤ, GeneratedByIntegralConstantsAnd vk T (c, a) →
      0 ≤ u 0 * order vk c + ∑ i : Fin r, u i.succ * (a i : ℚ) := by
    intro u hu c hc a hg
    have := (hsat (c, a) hc).1 ⟨1, one_pos, by simpa using hg⟩ u hu
    rwa [hdot] at this
  have hzero : ∀ u ∈ U, u 0 = 0 → ∀ i : Fin r, u i.succ = 0 := by
    intro u hu h0 i
    have hlin : ∀ a : Fin r → ℤ, 0 ≤ ∑ j : Fin r, u j.succ * (a j : ℚ) := by
      intro a
      obtain ⟨c, hc0, hg⟩ := hexp a
      have := hsat1 u hu c hc0 a hg
      rwa [h0, zero_mul, zero_add] at this
    have h1 := hlin (Pi.single i 1)
    have h2 := hlin (Pi.single i (-1))
    simp only [Pi.single_apply] at h1 h2
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at h1 h2
    simp at h1 h2
    linarith
  set Up := U.filter (fun u => 0 < u 0) with hUp
  choose rt hrt0 hrt using fun β : ℚ => exists_order_eq (vk := vk) β
  let eU : Fin Up.card ≃ Up := Up.equivFin.symm
  let t' : Fin Up.card → Fin r → kˣ := fun s i => Units.mk0 (rt ((eU s).1 i.succ / (eU s).1 0)) (hrt0 _)
  refine ⟨Up.card, t', ?_, fun q => ?_⟩
  · rw [Finset.card_pos]
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hall : ∀ u ∈ U, u 0 = 0 := by
      intro u hu
      refine le_antisymm (not_lt.1 fun h => ?_) (hu0 u hu)
      have : u ∈ Up := Finset.mem_filter.2 ⟨hu, h⟩
      rw [hne] at this; exact Finset.notMem_empty _ this
    have hin : ∃ n, 0 < n ∧ GeneratedByIntegralConstantsAnd vk T (((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹) ^ n, n • (0 : Fin r → ℤ)) := by
      refine (hsat ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹, 0) (inv_ne_zero hϖ0)).2 fun u hu => ?_
      rw [hdot, hall u hu]
      simp
    obtain ⟨n, hn, hg⟩ := hin
    rw [smul_zero] at hg
    have h1 := hno _ hg
    have h2 : 1 < vk ((DiscretelyValuedBaseSubfield.ϖ₀ vk)⁻¹) ^ n := by
      refine one_lt_pow₀ ?_ hn.ne'
      rw [map_inv₀]
      exact one_lt_inv_iff₀.2 ⟨pos_iff_ne_zero.2 ((Valuation.ne_zero_iff vk).2 hϖ0), DiscretelyValuedBaseSubfield.lt (vk := vk)⟩
    rw [map_pow] at h1
    exact absurd h1 (not_le.2 h2)
  · by_cases hq0 : q.1 = 0
    · refine ⟨fun _ => ?_, fun _ => fun s => by simp [hq0]⟩
      obtain ⟨c, -, n', c', hc', h1, h2⟩ := hexp q.2
      exact ⟨1, one_pos, n', 0, by simp, by simp [hq0], by simpa using h2⟩
    rw [hsat q hq0]
    have hval : ∀ s : Fin Up.card, vk (q.1 * ((∏ i, t' s i ^ q.2 i : kˣ) : k)) ≤ 1 ↔
        0 ≤ (eU s).1 0 * order vk q.1 + ∑ i : Fin r, (eU s).1 i.succ * (q.2 i : ℚ) := by
      intro s
      have hpos : 0 < (eU s).1 0 := (Finset.mem_filter.1 (eU s).2).2
      have hprod : ((∏ i, t' s i ^ q.2 i : kˣ) : k) = ∏ i, rt ((eU s).1 i.succ / (eU s).1 0) ^ q.2 i := by
        simp only [t', Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_mk0]
      have hP0 : ((∏ i, t' s i ^ q.2 i : kˣ) : k) ≠ 0 := Units.ne_zero _
      rw [valuation_le_one_iff_order_nonneg (mul_ne_zero hq0 hP0), order_mul hq0 hP0, hprod,
        order_prod _ _ (fun i _ => zpow_ne_zero _ (hrt0 _))]
      simp only [order_zpow (hrt0 _), hrt]
      have e : (eU s).1 0 * order vk q.1 + ∑ i : Fin r, (eU s).1 i.succ * (q.2 i : ℚ) =
          (eU s).1 0 * (order vk q.1 + ∑ i : Fin r, (q.2 i : ℚ) * ((eU s).1 i.succ / (eU s).1 0)) := by
        rw [mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by field_simp
      rw [e]
      exact (mul_nonneg_iff_of_pos_left hpos).symm
    constructor
    · intro hq u hu
      rw [hdot]
      rcases (hu0 u hu).lt_or_eq with hpos | h0
      · have hmem : u ∈ Up := Finset.mem_filter.2 ⟨hu, hpos⟩
        have := (hval (eU.symm ⟨u, hmem⟩)).1 (hq _)
        simpa using this
      · rw [← h0, zero_mul, zero_add]
        exact Finset.sum_nonneg fun i _ => by rw [hzero u hu h0.symm i, zero_mul]
    · intro h s
      rw [hval]
      have := h (eU s).1 (Finset.mem_filter.1 (eU s).2).1
      rwa [hdot] at this

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
