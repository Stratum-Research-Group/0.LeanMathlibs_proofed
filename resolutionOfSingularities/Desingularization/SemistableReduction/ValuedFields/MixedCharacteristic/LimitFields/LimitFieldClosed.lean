import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.BoundedFieldLimitField
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.OrthogonalBasis
import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.ValuationBalls.IteratedOperator
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.CountableValuedDensity.ValuationIndependentMorphism
open IntermediateField
open scoped NNReal
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.Tilting Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.GoodBasis Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.ValuationTower

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit

section
variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]

theorem exists_bound_of_algDependent {K₀ L : IntermediateField k Ω} (hV : Algebra.EssFiniteType k L)
    (halg : ∀ h ∈ L, IsAlgebraic K₀ h) : ∃ m : ℕ, ∀ a : Fin (m + 1) → Ω, (∀ i, a i ∈ L) →
      ∃ g : Fin (m + 1) → K₀, (∃ i, g i ≠ 0) ∧ ∑ i, (g i : Ω) * a i = 0 := by
  obtain ⟨s, hs⟩ := IntermediateField.essFiniteType_iff.1 hV
  have hsL : ∀ x ∈ (s : Set Ω), x ∈ L := fun x hx => by rw [← hs]; exact subset_adjoin _ _ hx
  have : FiniteDimensional K₀ (adjoin K₀ (s : Set Ω)) :=
    finiteDimensional_adjoin fun x hx => (halg x (hsL x hx)).isIntegral
  have hle : L ≤ (adjoin K₀ (s : Set Ω)).restrictScalars k := by
    rw [← hs, adjoin_le_iff]
    exact fun x hx => subset_adjoin K₀ _ hx
  refine ⟨Module.finrank K₀ (adjoin K₀ (s : Set Ω)), fun a ha => ?_⟩
  let a' : Fin (Module.finrank K₀ (adjoin K₀ (s : Set Ω)) + 1) → adjoin K₀ (s : Set Ω) :=
    fun i => ⟨a i, hle (ha i)⟩
  have hnl : ¬ LinearIndependent K₀ a' := fun h => by
    have := h.fintype_card_le_finrank
    simp at this
  obtain ⟨g, hg, hi⟩ := Fintype.not_linearIndependent_iff.1 hnl
  refine ⟨g, hi, ?_⟩
  have := congrArg (fun z : adjoin K₀ (s : Set Ω) => (z : Ω)) hg
  simpa [a', Algebra.smul_def] using this

end

variable {p : ℕ} [Fact p.Prime] {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω]
  {w : Valuation Ω ℝ≥0} [MixedCharValuedField p w]
variable {n : ℕ} {τb : Fin n → tiltIntegers p w}

theorem level_mono_field {K L : IntermediateField k Ω} (h : K ≤ L) (N : ℕ) :
    level K τb N ≤ level L τb N := by
  induction N with
  | zero => exact h
  | succ N ih => exact sup_le_sup_right ih _

theorem limitField_mono {K L : IntermediateField k Ω} (h : K ≤ L) : lattice K τb ≤ lattice L τb :=
  fractionSubring_mono (boundedSubring_mono (level_mono_field h))

theorem limitField_isClosed [IsAlgClosed k] {L : IntermediateField k Ω} (h : ValuationRingData L τb) {z : tiltMaximalIdeal p w}
    (hz : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ lattice L τb, tiltFieldValuation p w (z - y) < ε) : z ∈ lattice L τb := by
  obtain ⟨pb, hpb, hsh⟩ := TiltOfAlgebraicClosure.exists_sharp_eq_of_mem_tilt (p := p) (w := w) (p : k)
  rw [map_natCast] at hsh
  have hwpb : tiltFieldValuation p w pb = w (p : Ω) := by rw [← norm_fracSharp, hsh]
  have hpb0 : pb ≠ 0 := fun h => MixedCharValuedField.wp_ne (p := p) (w := w) (by rw [← hwpb, h, map_zero])
  have hpbL : pb ∈ lattice L τb := (lattice L τb).algebraMap_mem ⟨pb, hpb⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, tiltFieldValuation p w z * w (p : Ω) ^ j ≤ 1 := by
    by_cases hx0 : tiltFieldValuation p w z = 0
    · exact ⟨0, by simp [hx0]⟩
    obtain ⟨j, hj⟩ := _root_.exists_pow_lt_of_lt_one (inv_pos.2 (pos_iff_ne_zero.2 hx0))
      (MixedCharValuedField.wp_lt (p := p) (w := w))
    refine ⟨j, ?_⟩
    calc tiltFieldValuation p w z * w (p : Ω) ^ j ≤ tiltFieldValuation p w z * (tiltFieldValuation p w z)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hx0
  have hz1 : tiltFieldValuation p w (z * pb ^ j) ≤ 1 := by rw [map_mul, map_pow, hwpb]; exact hj
  obtain ⟨z₀, hz₀⟩ := integers_fracValuation.exists_of_le_one hz1
  have hpj1 : tiltFieldValuation p w (pb ^ j) ≤ 1 := by
    rw [map_pow, hwpb]; exact pow_le_one₀ zero_le (MixedCharValuedField.wp_lt (p := p) (w := w)).le
  have hmem : z₀ ∈ valuationBound L τb := by
    refine h.closed z₀ fun ε hε => ?_
    obtain ⟨y, hy, h1⟩ := hz (min ε 1) (lt_min hε one_pos)
    have h2 : tiltFieldValuation p w (z * pb ^ j - y * pb ^ j) < min ε 1 := by
      rw [← sub_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hpj1) h1
    have h3 : tiltFieldValuation p w (y * pb ^ j) ≤ 1 := by
      have : y * pb ^ j = z * pb ^ j - (z * pb ^ j - y * pb ^ j) := by ring
      rw [this]
      exact ((tiltFieldValuation p w).map_sub _ _).trans (max_le hz1 (h2.le.trans (min_le_right _ _)))
    obtain ⟨y₀, hy₀, hyy⟩ := isIntegral_limitField h (mul_mem hy (pow_mem hpbL j)) h3
    refine ⟨y₀, hy₀, ?_⟩
    rw [← fracValuation_algebraMap, map_sub, hz₀]
    change tiltFieldValuation p w (z * pb ^ j - inclusionMap p w y₀) < ε
    rw [← hyy]
    exact lt_of_lt_of_le h2 (min_le_left _ _)
  have : z = inclusionMap p w z₀ / pb ^ j := by
    change z = algebraMap _ _ z₀ / pb ^ j
    rw [hz₀, mul_div_cancel_right₀ _ (pow_ne_zero j hpb0)]
  rw [this]
  exact div_mem (inclusion_mem_lattice hmem) (pow_mem hpbL j)

theorem valuation_sum_le_half {ι : Type*} (s : Finset ι) (x : ι → tiltIntegers p w) (a : ι → Ω)
    (h : ∀ i ∈ s, w ((pthRoot 0 (x i) : Ω) - a i) ≤ tiltToQuotient p w) :
    w ((pthRoot 0 (∑ i ∈ s, x i) : Ω) - ∑ i ∈ s, a i) ≤ tiltToQuotient p w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact half_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
