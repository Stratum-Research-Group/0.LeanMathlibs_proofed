import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationBall
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

theorem root_add_pow (N j : ℕ) (x : tiltIntegers p w) : pthRoot (N + j) (x ^ p ^ N) = pthRoot j x := by
  rw [add_comm, ← root_rootComponent, rootComponent_apply_pow, rootComponent_pow]

theorem coe_root_add_pow (N j : ℕ) (z : tiltIntegers p w) : (pthRoot (N + j) z : Ω) ^ p ^ j = (pthRoot N z : Ω) := by
  have h := root_pow j (tiltPthRoot N z)
  rw [root_rootComponent, add_comm] at h
  have := congrArg (fun x : integers w => (x : Ω)) h
  simpa [pthRoot] using this

theorem valuation_pow_sub_le {a b : Ω} (hb : w b ≤ 1) (h : w (a - b) ≤ tiltToQuotient p w) (j : ℕ) :
    w (a ^ p ^ j - b ^ p ^ j) ≤ tiltToQuotient p w ^ (j + 1) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have ht1 : tiltToQuotient p w ^ (j + 1) ≤ 1 := pow_le_one₀ zero_le sqrtNormP_lt_one.le
    have htρ : tiltToQuotient p w ^ (j + 1) ≤ tiltToQuotient p w :=
      pow_le_of_le_one zero_le sqrtNormP_lt_one.le (Nat.succ_ne_zero j)
    have hb' : w (b ^ p ^ j) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hb
    rw [pow_succ p j, pow_mul, pow_mul]
    refine (norm_pow_sub_pow_le hb' ht1 ih).trans (max_le ?_ ?_)
    · calc (tiltToQuotient p w ^ (j + 1)) ^ p ≤ (tiltToQuotient p w ^ (j + 1)) ^ 2 :=
            pow_le_pow_of_le_one zero_le ht1 (Fact.out : p.Prime).two_le
        _ = tiltToQuotient p w ^ (j + 1) * tiltToQuotient p w ^ (j + 1) := sq _
        _ ≤ tiltToQuotient p w ^ (j + 1) * tiltToQuotient p w := by gcongr
        _ = tiltToQuotient p w ^ (j + 1 + 1) := (pow_succ _ _).symm
    · calc w (p : Ω) * tiltToQuotient p w ^ (j + 1) ≤ tiltToQuotient p w * tiltToQuotient p w ^ (j + 1) := by
            gcongr
            exact norm_p_le_sqrtNormP
        _ = tiltToQuotient p w ^ (j + 1 + 1) := (pow_succ' _ _).symm

theorem const_mem_closedBall_iff (F : IntermediateField k Ω) (z : tiltIntegers p w) :
    z ∈ valuationBoundTower p w (fun _ => F) ↔ ∀ N, MemAlgebraicClosure w F (pthRoot N z : Ω) := by
  constructor
  · intro hz N ε hε
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (sqrtNormP_lt_one (p := p) (w := w))
    obtain ⟨c, hc, h1⟩ := hz (N + j)
    refine ⟨c ^ p ^ j, pow_mem hc _, ?_⟩
    rw [← coe_root_add_pow N j z]
    refine lt_of_le_of_lt (valuation_pow_sub_le (valuation_le_one_of_half (norm_root_le_one _ z) h1) h1 j)
      (lt_of_le_of_lt ?_ hj)
    exact pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Nat.le_succ j)
  · intro hz N
    obtain ⟨c, hc, h1⟩ := hz N (tiltToQuotient p w) sqrtNormP_pos
    exact ⟨c, hc, h1.le⟩

theorem mem_openBall_iff (z : tiltIntegers p w) : z ∈ constantBound p w k ↔ algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w) z ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k := by
  rw [TiltOfAlgebraicClosure.mem_tilt, constantBound, const_mem_closedBall_iff]
  refine forall_congr' fun N => ?_
  rw [TiltOfAlgebraicClosure.pthRoot_algebraMap, untiltField_algebraMap]
  rfl

section
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem Tower.ascend (T : Tower L τb E Es d) (N : ℕ) {a : Ω} (ha : a ∈ level L τb N) (h1 : w a ≤ 1) :
    ∃ a' ∈ level L τb (N + 1), w a' ≤ 1 ∧ w (a' ^ p - a) ≤ tiltToQuotient p w := by
  obtain ⟨x, hx1, -, hx2⟩ := (T.existsSemistableGlobally N).2.2.2.2.2.2 a ha h1
  refine ⟨xCoord (tauPow τb (N + 1)) x, xCoord_mem (level_le_succ L τb N) (generatorAt_succ_mem L τb N) x, hx1, ?_⟩
  have h3 := (T.existsSemistableGlobally N).1 x hx1
  have : xCoord (tauPow τb (N + 1)) x ^ p - a =
      (xCoord (tauPow τb (N + 1)) x ^ p - yCoord (tauPow τb N) x) + (yCoord (tauPow τb N) x - a) := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le h3 hx2)

theorem Tower.surjective (T : Tower L τb E Es d) (N : ℕ) {a : Ω} (ha : a ∈ level L τb N) (h1 : w a ≤ 1) :
    ∃ z ∈ valuationBound L τb, w ((pthRoot N z : Ω) - a) ≤ tiltToQuotient p w := by
  let S : ∀ j, {a : Ω // a ∈ level L τb (N + j) ∧ w a ≤ 1} := fun j =>
    Nat.rec (motive := fun j => {a : Ω // a ∈ level L τb (N + j) ∧ w a ≤ 1}) ⟨a, ha, h1⟩
      (fun j s => ⟨(T.ascend (N + j) s.2.1 s.2.2).choose,
        (T.ascend (N + j) s.2.1 s.2.2).choose_spec.1,
        (T.ascend (N + j) s.2.1 s.2.2).choose_spec.2.1⟩) j
  have hS : ∀ j, w ((S (j + 1)).1 ^ p - (S j).1) ≤ tiltToQuotient p w := fun j =>
    (T.ascend (N + j) (S j).2.1 (S j).2.2).choose_spec.2.2
  obtain ⟨z', hz'⟩ := exists_of_seq_half (p := p) (fun j => (S j).1) (fun j => (S j).2.2) hS
  refine ⟨z' ^ p ^ N,
    T.mem_valuationBall_of_large fun M => ⟨N + M, Nat.le_add_left _ _, (S M).1, (S M).2.1, ?_⟩, ?_⟩
  · rw [root_add_pow]; exact hz' M
  · have := hz' 0
    rwa [← root_add_pow N 0 z'] at this

theorem Tower.norm_descend (T : Tower L τb E Es d) : ∀ N, ∀ b ∈ level L τb N, ∃ b' ∈ L, w b ^ p ^ N = w b'
  | 0, b, hb => ⟨b, hb, by simp⟩
  | N + 1, b, hb => by
    obtain ⟨x, rfl⟩ := (T.existsSemistableLocally N).1 b hb
    obtain ⟨b', hb', h⟩ := T.norm_descend N (yCoord (tauPow τb N) x) (yCoord_mem (T.generatorAt_mem N) x)
    exact ⟨b', hb', by rw [pow_succ', pow_mul, ((T.existsSemistableLocally N).2.2 x).2.2, h]⟩

theorem Tower.valuation_values [IsAlgClosed k] (T : Tower L τb E Es d) (j : ℕ) :
    ∀ a ∈ L, w a ≤ 1 → tiltToQuotient p w ^ (j + 1) < w a → ∃ z ∈ valuationBound L τb, tiltValuation p w z = w a := by
  have lift : ∀ a ∈ L, w a ≤ 1 → tiltToQuotient p w < w a → ∃ z ∈ valuationBound L τb, tiltValuation p w z = w a := by
    intro a ha h1 h2
    obtain ⟨z, hz, h3⟩ := T.surjective 0 ha h1
    refine ⟨z, hz, ?_⟩
    rw [← valuation_untilt]
    exact Valuation.map_eq_of_sub_lt w (lt_of_le_of_lt h3 h2)
  induction j with
  | zero => intro a ha h1 h2; exact lift a ha h1 (by simpa using h2)
  | succ j ih =>
    intro a ha h1 h2
    by_cases h3 : tiltToQuotient p w < w a
    · exact lift a ha h1 h3
    obtain ⟨ϖc, π, -, hs, hC, hv⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
    have hπ : w (algebraMap k Ω π) = tiltToQuotient p w := by rw [← hs, valuation_untilt, hv]
    obtain ⟨z, hz, h4⟩ := ih (a / algebraMap k Ω π) (L.div_mem ha (L.algebraMap_mem π))
      (by rw [map_div₀, hπ]; exact (div_le_one₀ sqrtNormP_pos).2 (not_lt.1 h3))
      (by rw [map_div₀, hπ, lt_div_iff₀ sqrtNormP_pos, ← pow_succ]; exact h2)
    refine ⟨ϖc * z, (valuationBound L τb).mul_mem (openBall_le_closedBall _ hC) hz, ?_⟩
    rw [map_mul, hv, h4, map_div₀, hπ, mul_div_cancel₀ _ sqrtNormP_pos.ne']

theorem exists_tower [IsAlgClosed k] (T : Tower L τb E Es d) : ValuationRingData L τb where
  base := openBall_le_closedBall _
  tau i N := ⟨tauPow τb N i, T.generatorAt_mem N i, by simp [tauPow]⟩
  closed := isClosed_closedBall _
  valring z hz z' hz' h := T.isValuationRing hz hz' h
  onto N a ha h1 := T.surjective N ha h1
  ker N z _ := norm_root_le_iff_pow N z _
  ker0 ϖc hC hv z hz h := T.isValuationRing hz (openBall_le_closedBall _ hC) (by rw [hv, ← valuation_untilt]; exact h)
  varpi := by
    obtain ⟨ϖc, π, hπ, hs, hC, -⟩ := exists_sqrt_uniformizer (p := p) (k := k) (w := w)
    exact ⟨ϖc, hC, by rw [hs, ← map_pow, hπ, map_natCast]⟩
  values t := by
    constructor
    · rintro ⟨z, hz, rfl⟩
      by_cases h0 : z = 0
      · exact ⟨0, L.zero_mem, by simp, by simp [h0]⟩
      obtain ⟨N, hN⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w)
        (pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 h0))
      obtain ⟨a, ha, h1⟩ := hz N
      have h2 : w a = w (pthRoot N z : Ω) := by
        refine Valuation.map_eq_of_sub_lt w ?_
        rw [Valuation.map_sub_swap]
        exact lt_of_le_of_lt h1 ((radius_lt_valuation_root_iff N z).2 hN)
      obtain ⟨b, hb, h3⟩ := T.norm_descend N a ha
      rw [h2, valuation_root_pow] at h3
      exact ⟨b, hb, by rw [← h3]; exact tiltValuation_le_one z, h3.symm⟩
    · rintro ⟨a, ha, h1, rfl⟩
      by_cases h0 : a = 0
      · exact ⟨0, (valuationBound L τb).zero_mem, by simp [h0]⟩
      obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((map_ne_zero w).2 h0))
        (sqrtNormP_lt_one (p := p) (w := w))
      exact T.valuation_values j a ha h1
        (lt_of_le_of_lt (pow_le_pow_of_le_one zero_le sqrtNormP_lt_one.le (Nat.le_succ j)) hj)
  res := ⟨fun z hz => let ⟨a, ha, h⟩ := hz 0; ⟨a, ha, lt_of_le_of_lt h sqrtNormP_lt_one⟩,
    fun a ha h1 => let ⟨z, hz, h⟩ := T.surjective 0 ha h1; ⟨z, hz, lt_of_le_of_lt h sqrtNormP_lt_one⟩⟩

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
