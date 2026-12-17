import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationRingData
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem isClosed_closedBall (F : ℕ → IntermediateField k Ω) (z : tiltIntegers p w)
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ valuationBoundTower p w F, tiltValuation p w (z - y) < ε) : z ∈ valuationBoundTower p w F := by
  intro N
  obtain ⟨y, hy, h1⟩ := h (tiltToQuotient p w ^ p ^ N) (pow_pos sqrtNormP_pos _)
  obtain ⟨a, ha, h2⟩ := hy N
  refine ⟨a, ha, ?_⟩
  have h3 := (norm_root_sub_le_iff N z y).2 h1.le
  have e : (pthRoot N z : Ω) - a = ((pthRoot N z : Ω) - (pthRoot N y : Ω)) + ((pthRoot N y : Ω) - a) := by ring
  rw [e]
  exact (w.map_add _ _).trans (max_le h3 h2)

theorem level_succ (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (N : ℕ) :
    level L τb (N + 1) = sumNorm (level L τb N) (tauPow τb (N + 1)) := rfl

theorem level_le_succ (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (N : ℕ) :
    level L τb N ≤ level L τb (N + 1) := le_sup_left

theorem level_mono (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) : Monotone (level L τb) :=
  monotone_nat_of_le_succ (level_le_succ L τb)

theorem generatorAt_succ_mem (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (N : ℕ) (i : Fin n) :
    tauPow τb (N + 1) i ∈ level L τb (N + 1) :=
  (le_sup_right : _ ≤ sumNorm (level L τb N) (tauPow τb (N + 1)))
    (IntermediateField.subset_adjoin k _ (Set.mem_range_self i))

theorem generatorAt_succ_pow {n : ℕ} (τb : Fin n → tiltIntegers p w) (N : ℕ) (i : Fin n) :
    tauPow τb (N + 1) i ^ p = tauPow τb N i := by
  have h := congrArg (fun x : integers w => (x : Ω)) (root_succ_pow N (τb i))
  simpa [tauPow] using h

theorem openBall_le_closedBall (F : ℕ → IntermediateField k Ω) : constantBound p w k ≤ valuationBoundTower p w F := boundedSubring_mono fun _ => bot_le

theorem monomial_mem {M : IntermediateField k Ω} {n q : ℕ} {t : Fin n → Ω} (h : ∀ i, t i ∈ M) (a : Fin n → Fin q) :
    monomial t a ∈ M := prod_mem fun i _ => pow_mem (h i) _

theorem yCoord_mem {M : IntermediateField k Ω} {n q : ℕ} {t : Fin n → Ω} (h : ∀ i, t i ∈ M)
    (x : (Fin n → Fin q) → M) : yCoord t x ∈ M :=
  sum_mem fun a _ => M.mul_mem (pow_mem (x a).2 _) (monomial_mem h a)

theorem xCoord_mem {M M' : IntermediateField k Ω} (hM : M ≤ M') {n q : ℕ} {t : Fin n → Ω} (h : ∀ i, t i ∈ M')
    (x : (Fin n → Fin q) → M) : xCoord t x ∈ M' :=
  sum_mem fun a _ => M'.mul_mem (hM (x a).2) (monomial_mem h a)

theorem exists_flat_const [IsAlgClosed k] (c : k) (hc : w (algebraMap k Ω c) ≤ 1) :
    ∃ z : tiltIntegers p w, untilt p w z = algebraMap k Ω c ∧ ∀ N, ∃ c' : k, (pthRoot N z : Ω) = algebraMap k Ω c' := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have step : ∀ c : k, ∃ c' : k, c' ^ p = c := fun c => IsAlgClosed.exists_pow_nat_eq c hp
  choose r hr using step
  let s : ℕ → k := fun N => r^[N] c
  have hs : ∀ N, s (N + 1) ^ p = s N := fun N => by
    simp only [s, Function.iterate_succ_apply']; exact hr _
  have h1 : ∀ N, w (algebraMap k Ω (s N)) ≤ 1 := by
    intro N
    induction N with
    | zero => exact hc
    | succ N ih =>
      rw [← hs N, map_pow, map_pow] at ih
      exact (pow_le_one_iff_of_nonneg zero_le hp.ne').1 ih
  let a : ℕ → integers w := fun N => ⟨algebraMap k Ω (s N), h1 N⟩
  have ha : ∀ N, a (N + 1) ^ p = a N := fun N => Subtype.ext (by
    show algebraMap k Ω (s (N + 1)) ^ p = algebraMap k Ω (s N)
    rw [← map_pow, hs])
  refine ⟨ofPthRootSeq a ha, ?_, fun N => ⟨s N, ?_⟩⟩
  · rw [untilt_apply, sharpInteger_ofSeq]; rfl
  · rw [root_ofSeq]

theorem const_mem_openBall {z : tiltIntegers p w} (h : ∀ N, ∃ c' : k, (pthRoot N z : Ω) = algebraMap k Ω c') : z ∈ constantBound p w k := by
  intro N
  obtain ⟨c', hc'⟩ := h N
  exact ⟨algebraMap k Ω c', (⊥ : IntermediateField k Ω).algebraMap_mem c', by rw [hc', sub_self, map_zero]; exact zero_le⟩

theorem exists_sqrt_uniformizer [IsAlgClosed k] : ∃ (ϖc : tiltIntegers p w) (π : k), π ^ 2 = (p : k) ∧ untilt p w ϖc = algebraMap k Ω π ∧
    ϖc ∈ constantBound p w k ∧ tiltValuation p w ϖc = tiltToQuotient p w := by
  obtain ⟨π, hπ⟩ := IsAlgClosed.exists_pow_nat_eq (p : k) (two_pos)
  have h2 : w (algebraMap k Ω π) ^ 2 = w (p : Ω) := by rw [← map_pow, ← map_pow, hπ, map_natCast]
  have h3 : w (algebraMap k Ω π) = tiltToQuotient p w := sqrtNormP_eq h2
  obtain ⟨z, hz, hc⟩ := exists_flat_const (p := p) (w := w) π (by rw [h3]; exact sqrtNormP_lt_one.le)
  exact ⟨z, π, hπ, hz, const_mem_openBall hc, by rw [← valuation_untilt, hz, h3]⟩

section
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem Tower.generatorAt_mem (T : Tower L τb E Es d) (N : ℕ) (i : Fin n) : tauPow τb N i ∈ level L τb N := (T.frame N).mem i

theorem Tower.descend (T : Tower L τb E Es d) (N : ℕ) {b : Ω} (hb : b ∈ level L τb (N + 1)) (h1 : w b ≤ 1) :
    ∃ b' ∈ level L τb N, w (b ^ p - b') ≤ tiltToQuotient p w := by
  obtain ⟨x, rfl⟩ := (T.existsSemistableLocally N).1 b hb
  exact ⟨yCoord (tauPow τb N) x, yCoord_mem (T.generatorAt_mem N) x, (T.existsSemistableGlobally N).1 x h1⟩

theorem Tower.descend_root (T : Tower L τb E Es d) (N : ℕ) {z : tiltIntegers p w}
    (h : ∃ a ∈ level L τb (N + 1), w ((pthRoot (N + 1) z : Ω) - a) ≤ tiltToQuotient p w) :
    ∃ a ∈ level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w := by
  obtain ⟨a, ha, h1⟩ := h
  have ha1 : w a ≤ 1 := valuation_le_one_of_half (norm_root_le_one _ z) h1
  obtain ⟨b, hb, h2⟩ := T.descend N ha ha1
  refine ⟨b, hb, ?_⟩
  have h3 : (pthRoot N z : Ω) = (pthRoot (N + 1) z : Ω) ^ p := by
    have e := congrArg (fun x : integers w => (x : Ω)) (root_succ_pow N z)
    simpa using e.symm
  have h4 := norm_pow_sub_pow_le_sqrtNormP ha1 h1
  have e : (pthRoot N z : Ω) - b = ((pthRoot (N + 1) z : Ω) ^ p - a ^ p) + (a ^ p - b) := by rw [h3]; ring
  rw [e]
  exact (w.map_add _ _).trans (max_le h4 h2)

theorem Tower.descend_root_le (T : Tower L τb E Es d) {M N : ℕ} (hMN : M ≤ N) {z : tiltIntegers p w}
    (h : ∃ a ∈ level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w) :
    ∃ a ∈ level L τb M, w ((pthRoot M z : Ω) - a) ≤ tiltToQuotient p w := by
  induction N, hMN using Nat.le_induction with
  | base => exact h
  | succ N _ ih => exact ih (T.descend_root N h)

theorem Tower.mem_valuationBall_of_large (T : Tower L τb E Es d) {z : tiltIntegers p w}
    (h : ∀ M, ∃ N ≥ M, ∃ a ∈ level L τb N, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w) : z ∈ valuationBound L τb := by
  intro M
  obtain ⟨N, hN, h1⟩ := h M
  exact T.descend_root_le hN h1

theorem radius_lt_valuation_root_iff (N : ℕ) (z : tiltIntegers p w) : tiltToQuotient p w < w (pthRoot N z : Ω) ↔ tiltToQuotient p w ^ p ^ N < tiltValuation p w z := by
  rw [← not_le, ← not_le, norm_root_le_iff_pow]

theorem coe_root_succ_pow (N : ℕ) (z : tiltIntegers p w) : (pthRoot (N + 1) z : Ω) ^ p = (pthRoot N z : Ω) := by
  have e := congrArg (fun x : integers w => (x : Ω)) (root_succ_pow N z)
  simpa using e

theorem Tower.isValuationRing (T : Tower L τb E Es d) {z z' : tiltIntegers p w} (hz : z ∈ valuationBound L τb) (hz' : z' ∈ valuationBound L τb)
    (h : tiltValuation p w z ≤ tiltValuation p w z') : ∃ u ∈ valuationBound L τb, z = z' * u := by
  by_cases h0 : z' = 0
  · subst h0
    rw [map_zero, nonpos_iff_eq_zero, tiltValuation_eq_zero] at h
    exact ⟨0, (valuationBound L τb).zero_mem, by rw [h, mul_zero]⟩
  obtain ⟨u, hu⟩ := dvd_of_valuation_le h
  refine ⟨u, T.mem_valuationBall_of_large fun M => ?_, hu⟩
  obtain ⟨m, hm⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w) (pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 h0))
  refine ⟨max M m, le_max_left _ _, ?_⟩
  set N := max M m with hN
  have hβ0 : tiltToQuotient p w < w (pthRoot N z' : Ω) := by
    rw [radius_lt_valuation_root_iff]
    exact lt_of_le_of_lt (pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le
      (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (le_max_right M m))) hm
  obtain ⟨a, ha, h1⟩ := hz (N + 1)
  obtain ⟨b, hb, h2⟩ := hz' (N + 1)
  set Z : Ω := (pthRoot (N + 1) z : Ω) with hZ
  set Z' : Ω := (pthRoot (N + 1) z' : Ω) with hZ'
  set U : Ω := (pthRoot (N + 1) u : Ω) with hU
  have hZU : Z = Z' * U := by rw [hZ, hu, root_mul]; rfl
  have hU1 : w U ≤ 1 := norm_root_le_one _ u
  have hβp : w Z' ^ p = w (pthRoot N z' : Ω) := by rw [← map_pow, hZ', coe_root_succ_pow]
  have hβ : tiltToQuotient p w < w Z' := by
    refine lt_of_lt_of_le hβ0 ?_
    rw [← hβp]
    exact pow_le_of_le_one zero_le (norm_root_le_one _ z') (Fact.out : p.Prime).ne_zero
  have hbβ : w b = w Z' := by
    have e : w (b - Z') < w Z' := by rw [Valuation.map_sub_swap]; exact lt_of_le_of_lt h2 hβ
    exact Valuation.map_eq_of_sub_lt w e
  have hb0 : b ≠ 0 := fun h => by
    rw [h, map_zero] at hbβ
    exact absurd hβ (by rw [← hbβ]; exact not_lt.2 zero_le)
  have hβpos : 0 < w Z' := lt_of_le_of_lt zero_le hβ
  have hq : w (a / b - U) ≤ tiltToQuotient p w / w Z' := by
    have e1 : a / b - U = ((a - Z) + U * (Z' - b)) / b := by
      field_simp
      rw [hZU]; ring
    rw [e1, map_div₀, hbβ]
    refine div_le_div_of_nonneg_right ?_ zero_le
    refine (w.map_add _ _).trans (max_le (by rw [Valuation.map_sub_swap]; exact h1) ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le hU1).trans h2
  have ht : tiltToQuotient p w / w Z' ≤ 1 := (div_le_one₀ hβpos).2 hβ.le
  have hq1 : w (a / b) ≤ 1 := by
    have e : a / b = (a / b - U) + U := by ring
    rw [e]
    exact (w.map_add _ _).trans (max_le (hq.trans ht) hU1)
  have hpow : w ((a / b) ^ p - U ^ p) ≤ tiltToQuotient p w := by
    refine (norm_pow_sub_pow_le hU1 ht hq).trans (max_le ?_ ?_)
    · rw [div_pow, hβp, div_le_iff₀ (lt_of_le_of_lt zero_le hβ0)]
      calc tiltToQuotient p w ^ p ≤ tiltToQuotient p w ^ 2 :=
            pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Fact.out : p.Prime).two_le
        _ = tiltToQuotient p w * tiltToQuotient p w := sq _
        _ ≤ tiltToQuotient p w * w (pthRoot N z' : Ω) := by gcongr
    · exact (mul_le_of_le_one_right zero_le ht).trans norm_p_le_sqrtNormP
  obtain ⟨q', hq', h3⟩ := T.descend N ((level L τb (N + 1)).div_mem ha hb) hq1
  refine ⟨q', hq', ?_⟩
  have e : (pthRoot N u : Ω) - q' = -((a / b) ^ p - U ^ p) + ((a / b) ^ p - q') := by
    rw [hU, coe_root_succ_pow]; ring
  rw [e]
  exact (w.map_add _ _).trans (max_le (by rw [Valuation.map_neg]; exact hpow) h3)

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
