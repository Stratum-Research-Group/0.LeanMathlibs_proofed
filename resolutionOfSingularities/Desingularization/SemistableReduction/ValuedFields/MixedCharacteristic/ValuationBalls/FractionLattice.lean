import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.ValuationBallTower
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]

variable (p w) in
noncomputable abbrev inclusionMap : tiltIntegers p w →+* tiltMaximalIdeal p w := algebraMap (tiltIntegers p w) (tiltMaximalIdeal p w)

theorem inclusion_injective {a b : tiltIntegers p w} (h : inclusionMap p w a = inclusionMap p w b) : a = b :=
  IsFractionRing.injective (tiltIntegers p w) (tiltMaximalIdeal p w) h

theorem inclusion_ne_zero {b : tiltIntegers p w} (hb : b ≠ 0) : inclusionMap p w b ≠ 0 := algebraMap_ne_zero hb

theorem ball_div_mem {c : tiltMaximalIdeal p w} (hc : c ∈ TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) :
    ∃ a ∈ constantBound p w k, ∃ b ∈ constantBound p w k, b ≠ 0 ∧ c = inclusionMap p w a / inclusionMap p w b := by
  rcases le_total (tiltFieldValuation p w c) 1 with h | h
  · obtain ⟨z, rfl⟩ := integers_fracValuation.exists_of_le_one h
    exact ⟨z, (mem_openBall_iff z).2 hc, 1, (constantBound p w k).one_mem, one_ne_zero, by simp⟩
  · have h' : tiltFieldValuation p w c⁻¹ ≤ 1 := by rw [map_inv₀]; exact inv_le_one_of_one_le₀ h
    obtain ⟨z, hz⟩ := integers_fracValuation.exists_of_le_one h'
    have hc0 : c ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact absurd h (not_le.2 one_pos)
    refine ⟨1, (constantBound p w k).one_mem, z, (mem_openBall_iff z).2 (by rw [hz]; exact inv_mem hc), ?_, ?_⟩
    · rintro rfl
      rw [map_zero] at hz
      exact inv_ne_zero hc0 hz.symm
    · change c = inclusionMap p w 1 / algebraMap _ _ z
      rw [hz, map_one, one_div, inv_inv]

noncomputable def fractionField (R : Subring (tiltIntegers p w)) (hR : constantBound p w k ≤ R) :
    IntermediateField (TiltOfAlgebraicClosure.completedAlgebraicClosureTilt p w k) (tiltMaximalIdeal p w) where
  carrier := {x | ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = inclusionMap p w a / inclusionMap p w b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * a', R.mul_mem ha ha', b * b', R.mul_mem hb hb', mul_ne_zero hb0 hb0', by
      rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, R.one_mem, 1, R.one_mem, one_ne_zero, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨a', ha', b', hb', hb0', rfl⟩
    exact ⟨a * b' + b * a', R.add_mem (R.mul_mem ha hb') (R.mul_mem hb ha'), b * b', R.mul_mem hb hb',
      mul_ne_zero hb0 hb0', by
        rw [div_add_div _ _ (inclusion_ne_zero hb0) (inclusion_ne_zero hb0'), map_add, map_mul, map_mul, map_mul]⟩
  zero_mem' := ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp⟩
  algebraMap_mem' := by
    intro c
    obtain ⟨a, ha, b, hb, hb0, h⟩ := ball_div_mem c.2
    exact ⟨a, hR ha, b, hR hb, hb0, h⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by simp [ha0]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem mem_fractionSubring_iff (R : Subring (tiltIntegers p w)) (hR : constantBound p w k ≤ R) (x : tiltMaximalIdeal p w) :
    x ∈ fractionTower p w k R ↔ ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x = inclusionMap p w a / inclusionMap p w b := by
  constructor
  · intro hx
    have : fractionTower p w k R ≤ fractionField R hR := by
      rw [fractionTower, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨a, ha, 1, R.one_mem, one_ne_zero, by simp⟩
    exact this hx
  · rintro ⟨a, ha, b, hb, -, rfl⟩
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨b, hb, rfl⟩)

theorem inclusion_mem_fractionSubring (R : Subring (tiltIntegers p w)) {a : tiltIntegers p w} (ha : a ∈ R) : inclusionMap p w a ∈ fractionTower p w k R :=
  IntermediateField.subset_adjoin _ _ ⟨a, ha, rfl⟩

theorem fractionSubring_mono {R R' : Subring (tiltIntegers p w)} (h : R ≤ R') : fractionTower p w k R ≤ fractionTower p w k R' :=
  IntermediateField.adjoin.mono _ _ _ (Set.image_mono h)

section
variable {L : IntermediateField k Ω} {n : ℕ} {τb : Fin n → tiltIntegers p w} {E : ℝ≥0} {Es : ℕ → ℝ≥0}
  {d : ∀ N, Fin n → Derivation k (level L τb N) (level L τb N)}

theorem mem_lattice_iff (x : tiltMaximalIdeal p w) :
    x ∈ lattice L τb ↔ ∃ a ∈ valuationBound L τb, ∃ b ∈ valuationBound L τb, b ≠ 0 ∧ x = inclusionMap p w a / inclusionMap p w b :=
  mem_fractionSubring_iff _ (openBall_le_closedBall _) x

theorem inclusion_mem_lattice {a : tiltIntegers p w} (ha : a ∈ valuationBound L τb) : inclusionMap p w a ∈ lattice L τb := inclusion_mem_fractionSubring _ ha

theorem Tower.integral_lattice (T : Tower L τb E Es d) {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) (h1 : tiltFieldValuation p w x ≤ 1) :
    ∃ z ∈ valuationBound L τb, x = inclusionMap p w z := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := (mem_lattice_iff x).1 hx
  have hb' : tiltValuation p w b ≠ 0 := fun h => hb0 (tiltValuation_eq_zero.1 h)
  rw [map_div₀, fracValuation_algebraMap, fracValuation_algebraMap, div_le_one₀ (pos_iff_ne_zero.2 hb')] at h1
  obtain ⟨u, hu, rfl⟩ := T.isValuationRing ha hb h1
  exact ⟨u, hu, by rw [map_mul, mul_div_cancel_left₀ _ (inclusion_ne_zero hb0)]⟩

theorem Tower.exists_denominator (T : Tower L τb E Es d) {π : tiltIntegers p w} (hπ : π ∈ valuationBound L τb) (h0 : π ≠ 0)
    (h1 : tiltValuation p w π < 1) {x : tiltMaximalIdeal p w} (hx : x ∈ lattice L τb) :
    ∃ z ∈ valuationBound L τb, ∃ j : ℕ, x = inclusionMap p w z / inclusionMap p w π ^ j := by
  have hj : ∃ j : ℕ, tiltFieldValuation p w x * tiltValuation p w π ^ j ≤ 1 := by
    by_cases hx0 : tiltFieldValuation p w x = 0
    · exact ⟨0, by simp [hx0]⟩
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hx0)) h1
    refine ⟨j, ?_⟩
    calc tiltFieldValuation p w x * tiltValuation p w π ^ j ≤ tiltFieldValuation p w x * (tiltFieldValuation p w x)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hx0
  obtain ⟨j, hj⟩ := hj
  obtain ⟨z, hz, h⟩ := T.integral_lattice (x := x * inclusionMap p w π ^ j) (mul_mem hx (pow_mem (inclusion_mem_lattice hπ) j))
    (by rw [map_mul, map_pow, fracValuation_algebraMap]; exact hj)
  exact ⟨z, hz, j, by rw [← h, mul_div_cancel_right₀ _ (pow_ne_zero j (inclusion_ne_zero h0))]⟩

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower
