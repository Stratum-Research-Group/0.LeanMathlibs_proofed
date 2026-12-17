import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.SemistableReductionMixedChar.KummerExtensions.Roots
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open IntermediateField Polynomial
open scoped NNReal Topology
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

theorem exists_bezout (K : IntermediateField k Ω) {n i : ℕ} (hn : n.Prime) (hi0 : 0 < i) (hin : i < n) {r : ℝ≥0} (hr : r ≠ 0) {e d : Ω}
    (he : e ∈ K) (hd : d ∈ K) (h1 : r ^ n = w e) (h2 : r ^ i = w d) : ∃ c ∈ K, w c = r := by
  have hcop : Nat.Coprime i n :=
    Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hn).2 (Nat.not_dvd_of_pos_of_lt hi0 hin))
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hcop hn.one_lt
  obtain ⟨q, hq⟩ : ∃ q, i * m = n * q + 1 := ⟨i * m / n, by have := Nat.div_add_mod (i * m) n; omega⟩
  refine ⟨d ^ m / e ^ q, K.div_mem (pow_mem hd _) (pow_mem he _), ?_⟩
  rw [map_div₀, map_pow, map_pow, ← h1, ← h2, ← pow_mul, ← pow_mul, hq, pow_succ,
    mul_div_cancel_left₀ _ (pow_ne_zero _ hr)]

theorem tame_bound (K : IntermediateField k Ω) {n : ℕ} {u : Ω} (hu0 : u ≠ 0)
    (hu : ∀ i, 0 < i → i < n → ∀ c ∈ K, w c ≠ w u ^ i) (G : K[X]) (hdeg : G.natDegree < n) (i : ℕ) :
    w (G.coeff i : Ω) * w u ^ i ≤ w (aeval u G) := by
  classical
  have hn : 0 < n := by omega
  set φ : ℕ → ℝ≥0 := fun j => w (G.coeff j : Ω) * w u ^ j with hφ
  obtain ⟨j0, hj0, hmax⟩ := Finset.exists_max_image (Finset.range n) φ ⟨0, Finset.mem_range.2 hn⟩
  have hsum : aeval u G = ∑ j ∈ Finset.range n, (G.coeff j : Ω) * u ^ j := by
    rw [aeval_eq_sum_range' hdeg]
    exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
  have hwu : w u ≠ 0 := (Valuation.ne_zero_iff w).2 hu0
  have hi : φ i ≤ φ j0 := by
    by_cases hin : i < n
    · exact hmax i (Finset.mem_range.2 hin)
    · have : G.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hφ, this]
  change φ i ≤ _
  by_cases h0 : φ j0 = 0
  · exact (hi.trans h0.le).trans zero_le
  have aux : ∀ j j' : ℕ, j < j' → j' < n → φ j = φ j' → φ j' ≠ 0 → False := by
    intro j j' hl hj' heq h0'
    have hc0 : w (G.coeff j' : Ω) ≠ 0 := left_ne_zero_of_mul h0'
    apply hu (j' - j) (by omega) (by omega) ((G.coeff j : Ω) / (G.coeff j' : Ω)) (K.div_mem (G.coeff j).2 (G.coeff j').2)
    rw [map_div₀, div_eq_iff hc0]
    have e : w u ^ j' = w u ^ (j' - j) * w u ^ j := by rw [← pow_add]; congr 1; omega
    apply mul_right_cancel₀ (pow_ne_zero j hwu)
    calc w (G.coeff j : Ω) * w u ^ j = w (G.coeff j' : Ω) * w u ^ j' := heq
      _ = w u ^ (j' - j) * w (G.coeff j' : Ω) * w u ^ j := by rw [e]; ring
  have hlt : ∀ j ∈ (Finset.range n).erase j0, w ((G.coeff j : Ω) * u ^ j) < φ j0 := by
    intro j hj
    obtain ⟨hne, hjn⟩ := Finset.mem_erase.1 hj
    rw [map_mul, map_pow]
    refine lt_of_le_of_ne (hmax j hjn) fun heq => ?_
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact aux j j0 hl (Finset.mem_range.1 hj0) heq h0
    · exact aux j0 j hl (Finset.mem_range.1 hjn) heq.symm (by rw [show φ j = φ j0 from heq]; exact h0)
  have h2 : w (∑ j ∈ (Finset.range n).erase j0, (G.coeff j : Ω) * u ^ j) < φ j0 := Valuation.map_sum_lt w h0 hlt
  have h3 : w ((G.coeff j0 : Ω) * u ^ j0) = φ j0 := by rw [map_mul, map_pow]
  have h4 : w (aeval u G) = φ j0 := by
    rw [hsum, ← Finset.add_sum_erase _ _ hj0, Valuation.map_add_eq_of_lt_left w (by rw [h3]; exact h2), h3]
  rw [h4]; exact hi

theorem tail_bound (hG : Desingularization.SemistableReduction.PositiveCharUniformization.IsAlgClosedNontrivialCountableValued (w.comap (algebraMap k Ω))) (K : IntermediateField k Ω) {n : ℕ} (hn : n.Prime) {r : ℝ≥0}
    (hr : 0 < r) {e : Ω} (he : e ∈ K) (hre : r ^ n = w e) (G : K[X]) (hdeg : G.natDegree < n)
    (hle : ∀ i, w (G.coeff i : Ω) * r ^ i ≤ 1) :
    ∃ c ∈ K, c ≠ 0 ∧ r ≤ w c ∧ ∀ i, w (G.coeff i : Ω) * w c ^ i ≤ 1 := by
  by_cases hK : ∃ c ∈ K, w c = r
  · obtain ⟨c, hc, rfl⟩ := hK
    exact ⟨c, hc, fun h => by rw [h, map_zero] at hr; exact lt_irrefl _ hr, le_rfl, hle⟩
  have hlt : ∀ i ∈ Finset.range n, i ≠ 0 → w (G.coeff i : Ω) * r ^ i < 1 := by
    intro i hi hi0
    refine lt_of_le_of_ne (hle i) fun heq => hK ?_
    exact exists_bezout w K hn (Nat.pos_of_ne_zero hi0) (Finset.mem_range.1 hi) hr.ne' he (K.inv_mem (G.coeff i).2) hre
      (by rw [map_inv₀]; exact eq_inv_of_mul_eq_one_right heq)
  have hev : ∀ᶠ s in 𝓝[>] r, ∀ i ∈ Finset.range n, i ≠ 0 → w (G.coeff i : Ω) * s ^ i < 1 := by
    rw [Filter.eventually_all_finset]
    intro i hi
    by_cases hi0 : i = 0
    · exact Filter.Eventually.of_forall fun _ h => absurd hi0 h
    · exact (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.RootCloseness.eventually_mul_pow_lt _ _ _ _ (hlt i hi hi0)).mono fun s hs _ => hs
  obtain ⟨s, hs1, hs2⟩ := (hev.and self_mem_nhdsWithin).exists
  obtain ⟨γ, hγ0, h1, h2⟩ := PositiveCharacteristic.CountableValuedDensity.dense_of_isAlgClosedNontrivialCountableValued hG hr hs2
  refine ⟨algebraMap k Ω γ, K.algebraMap_mem γ, by simpa using hγ0, h1.le, fun i => ?_⟩
  by_cases hin : i < n
  · by_cases hi0 : i = 0
    · subst hi0; simpa using hle 0
    · exact (mul_le_mul' le_rfl (pow_le_pow_left' h2.le i)).trans (hs1 i (Finset.mem_range.2 hin) hi0).le
  · have : G.coeff i = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    simp [this]

theorem mem_adjoin_of (K : IntermediateField k Ω) {n : ℕ} {b h c : Ω} (hc : c ∈ K) (hc0 : c ≠ 0) (G : K[X]) (hdeg : G.natDegree < n)
    (hle : ∀ i, w (G.coeff i : Ω) * w c ^ i ≤ 1) : IsInAdjoinRoot w K n ((b - h) / c) (aeval (b - h) G) := by
  have hc0' : (⟨c, hc⟩ : K) ≠ 0 := fun h0 => hc0 (congrArg Subtype.val h0)
  refine ⟨G.comp (C (⟨c, hc⟩ : K) * X), fun i => ?_, ?_, ?_⟩
  · rw [comp_C_mul_X_coeff]
    change w ((G.coeff i : Ω) * c ^ i) ≤ 1
    rw [map_mul, map_pow]; exact hle i
  · rw [natDegree_comp, natDegree_C_mul_X _ hc0', mul_one]; exact hdeg
  · rw [aeval_comp]
    simp only [map_mul, aeval_X, aeval_C]
    change aeval (c * ((b - h) / c)) G = _
    rw [mul_div_cancel₀ _ hc0]

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.MixedCharacteristic.KummerExtension
