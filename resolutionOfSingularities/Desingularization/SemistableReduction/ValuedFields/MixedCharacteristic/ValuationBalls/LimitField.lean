import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.SemistableExtension
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.PsiMap
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem mem_iSup_level_iff {a : Ω} : a ∈ ⨆ M, level L τb M ↔ ∃ M, a ∈ level L τb M := by
  rw [← SetLike.mem_coe, IntermediateField.coe_iSup_of_directed (level_mono L τb).directed_le, Set.mem_iUnion]
  rfl

theorem valuationSubring_le_iSup (M : ℕ) : valuationBoundMonomial L τb M ≤ limitValuation L τb := boundedSubring_mono fun N => le_iSup (level L τb) (M + N)

theorem valuationSubring_mono {M M' : ℕ} (h : M ≤ M') : valuationBoundMonomial L τb M ≤ valuationBoundMonomial L τb M' :=
  boundedSubring_mono fun N => level_mono L τb (Nat.add_le_add_right h N)

theorem root_mem_valuationSubring {y : tiltIntegers p w} (hy : y ∈ valuationBound L τb) (M : ℕ) : tiltPthRoot M y ∈ valuationBoundMonomial L τb M := fun N => by
  rw [root_rootComponent, add_comm]; exact hy (M + N)

theorem Tower.exists_root (T : Tower L τb E Es d) (M : ℕ) (z : tiltIntegers p w) : z ∈ valuationBoundMonomial L τb M ↔ z ^ p ^ M ∈ valuationBound L τb := by
  constructor
  · intro hz
    refine T.mem_valuationBall_of_large fun N => ⟨M + N, Nat.le_add_left _ _, ?_⟩
    rw [root_add_pow]; exact hz N
  · intro hz N
    rw [← root_add_pow M N z]; exact hz (M + N)

theorem Tower.surjective_iSup (T : Tower L τb E Es d) {a : Ω} (ha : a ∈ ⨆ M, level L τb M) (h1 : w a ≤ 1) :
    ∃ z ∈ limitValuation L τb, w (untilt p w z - a) ≤ tiltToQuotient p w := by
  obtain ⟨M, hM⟩ := mem_iSup_level_iff.1 ha
  obtain ⟨y, hy, h⟩ := T.surjective M hM h1
  refine ⟨tiltPthRoot M y, valuationSubring_le_iSup M (root_mem_valuationSubring hy M), ?_⟩
  have : untilt p w (tiltPthRoot M y) = (pthRoot M y : Ω) := rfl
  rw [this]; exact h

theorem Tower.dense_iSup (T : Tower L τb E Es d) {z : tiltIntegers p w} (hz : z ∈ limitValuation L τb) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ M, ∃ y ∈ valuationBoundMonomial L τb M, tiltValuation p w (z - y) < ε := by
  obtain ⟨N, hN⟩ := exists_sqrtNormP_pow_lt (p := p) (w := w) hε
  obtain ⟨a, ha, h⟩ := hz N
  obtain ⟨M, hM⟩ := mem_iSup_level_iff.1 ha
  obtain ⟨y, hy, h'⟩ := T.surjective (N + M) (level_mono L τb (Nat.le_add_left M N) hM) (valuation_le_one_of_half (norm_root_le_one N z) h)
  refine ⟨M, tiltPthRoot M y, root_mem_valuationSubring hy M, lt_of_le_of_lt ?_ hN⟩
  rw [← norm_root_sub_le_iff, root_rootComponent]
  have : (pthRoot N z : Ω) - (pthRoot (N + M) y : Ω) = ((pthRoot N z : Ω) - a) - ((pthRoot (N + M) y : Ω) - a) := by ring
  rw [this]
  exact (w.map_sub _ _).trans (max_le h h')

theorem Tower.isClosed_limit (T : Tower L τb E Es d) {x : tiltMaximalIdeal p w}
    (h : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ lattice L τb, tiltFieldValuation p w (x - y) < ε) : x ∈ lattice L τb := by
  obtain ⟨y₀, hy₀, h0⟩ := h 1 one_pos
  obtain ⟨z, hz⟩ := integers_fracValuation.exists_of_le_one h0.le
  have hzV : z ∈ valuationBound L τb := isClosed_closedBall _ _ fun ε hε => by
    obtain ⟨y, hy, h1⟩ := h (min ε 1) (lt_min hε one_pos)
    have h2 : tiltFieldValuation p w (y - y₀) ≤ 1 := by
      have : y - y₀ = (x - y₀) - (x - y) := by ring
      rw [this]
      exact (Valuation.map_sub _ _ _).trans (max_le h0.le (h1.le.trans (min_le_right _ _)))
    obtain ⟨z', hz', e⟩ := T.integral_lattice (sub_mem hy hy₀) h2
    refine ⟨z', hz', ?_⟩
    rw [← fracValuation_algebraMap, map_sub, hz]
    change tiltFieldValuation p w (x - y₀ - inclusionMap p w z') < ε
    rw [← e, sub_sub_sub_cancel_right]
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have : x = inclusionMap p w z + y₀ := by
    change x = algebraMap _ _ z + y₀
    rw [hz]; ring
  rw [this]
  exact add_mem (inclusion_mem_lattice hzV) hy₀

def initialForm (L : IntermediateField k Ω) {n : ℕ} (τb : Fin n → tiltIntegers p w) (M : ℕ) (u : tiltMaximalIdeal p w) : Prop := u ^ p ^ M ∈ lattice L τb

theorem initialForm.add {M : ℕ} {u u' : tiltMaximalIdeal p w} (h : initialForm L τb M u) (h' : initialForm L τb M u') : initialForm L τb M (u + u') := by
  rw [initialForm, add_pow_char_pow]; exact add_mem h h'

theorem initialForm.sub {M : ℕ} {u u' : tiltMaximalIdeal p w} (h : initialForm L τb M u) (h' : initialForm L τb M u') : initialForm L τb M (u - u') := by
  rw [initialForm, sub_pow_char_pow]; exact sub_mem h h'

theorem initialForm.succ {M : ℕ} {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : initialForm L τb (M + 1) u := by
  rw [initialForm, pow_succ, pow_mul]; exact pow_mem h p

theorem initialForm.mono {M M' : ℕ} (hM : M ≤ M') {u : tiltMaximalIdeal p w} (h : initialForm L τb M u) : initialForm L τb M' u := by
  induction M', hM using Nat.le_induction with
  | base => exact h
  | succ N _ ih => exact ih.succ

theorem initialForm.of_mem {u : tiltMaximalIdeal p w} (h : u ∈ lattice L τb) (M : ℕ) : initialForm L τb M u := pow_mem h _

theorem Tower.mem_limitModule_map (T : Tower L τb E Es d) {M : ℕ} {z : tiltIntegers p w} (hz : z ∈ valuationBoundMonomial L τb M) : initialForm L τb M (inclusionMap p w z) := by
  rw [initialForm, ← map_pow]; exact inclusion_mem_lattice ((T.exists_root M z).1 hz)

theorem Tower.dense_limitField (T : Tower L τb E Es d) {x : tiltMaximalIdeal p w} (hx : x ∈ latticeLimit L τb) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ M u, initialForm L τb M u ∧ tiltFieldValuation p w (x - u) < ε := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (mem_fractionSubring_iff _ (openBall_le_closedBall _) x).1 hx
  have hβ : 0 < tiltValuation p w b := pos_iff_ne_zero.2 (mt tiltValuation_eq_zero.1 hb0)
  have hη : 0 < min (tiltValuation p w b) (ε * (tiltValuation p w b * tiltValuation p w b)) := lt_min hβ (mul_pos hε (mul_pos hβ hβ))
  obtain ⟨M₁, a', ha', h1⟩ := T.dense_iSup ha hη
  obtain ⟨M₂, b', hb', h2⟩ := T.dense_iSup hb hη
  have hbb : tiltValuation p w b' = tiltValuation p w b := by
    refine Valuation.map_eq_of_sub_lt _ ?_
    rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le h2 (min_le_left _ _)
  have hb'0 : b' ≠ 0 := fun h => by rw [h, map_zero] at hbb; exact hβ.ne hbb
  refine ⟨max M₁ M₂, inclusionMap p w a' / inclusionMap p w b', ?_, ?_⟩
  · rw [initialForm, div_pow]
    exact div_mem (T.mem_limitModule_map (valuationSubring_mono (le_max_left _ _) ha')) (T.mem_limitModule_map (valuationSubring_mono (le_max_right _ _) hb'))
  · have e : inclusionMap p w a / inclusionMap p w b - inclusionMap p w a' / inclusionMap p w b' =
        inclusionMap p w ((a - a') * b' - a' * (b - b')) / (inclusionMap p w b * inclusionMap p w b') := by
      rw [div_sub_div _ _ (inclusion_ne_zero hb0) (inclusion_ne_zero hb'0), ← map_mul, ← map_mul, ← map_sub]
      congr 2; ring
    rw [e, map_div₀, map_mul, fracValuation_algebraMap, fracValuation_algebraMap, fracValuation_algebraMap, hbb, div_lt_iff₀ (mul_pos hβ hβ)]
    refine lt_of_le_of_lt ((Valuation.map_sub _ _ _).trans (max_le ?_ ?_))
      (lt_of_lt_of_le (max_lt h1 h2) (min_le_right _ _))
    · rw [map_mul]; exact (mul_le_of_le_one_right zero_le (tiltValuation_le_one _)).trans (le_max_left _ _)
    · rw [map_mul]; exact (mul_le_of_le_one_left zero_le (tiltValuation_le_one _)).trans (le_max_right _ _)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
