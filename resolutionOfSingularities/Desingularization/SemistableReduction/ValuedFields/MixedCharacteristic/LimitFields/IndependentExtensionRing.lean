import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ValuationRingUniformizerDecomposition
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {Ωb : Type u} [Field Ωb] [CharP Ωb p]
  [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

def extensionRing (T : IsTilt p w wb sh) (hp1 : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {EE : Subfield Ωb}
    (hroot : ∀ N, ∀ z ∈ EE, root p N z ∈ EE) {pb : Ωb} (hpb : pb ∈ EE) (hsh : sh pb = (p : Ω)) : Subfield Ω where
  carrier := {y | ∃ j : ℕ, (p : Ω) ^ j * y ∈ adjoinRing T EE}
  zero_mem' := ⟨0, by simp⟩
  one_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    have : (p : Ω) ^ (j + j') * (a + b) = (p : Ω) ^ j' * ((p : Ω) ^ j * a) + (p : Ω) ^ j * ((p : Ω) ^ j' * b) := by
      rw [pow_add]; ring
    rw [this]
    exact (adjoinRing T EE).add_mem ((adjoinRing T EE).mul_mem ((adjoinRing T EE).pow_mem (natCast_mem _ p) _) hj)
      ((adjoinRing T EE).mul_mem ((adjoinRing T EE).pow_mem (natCast_mem _ p) _) hj')
  neg_mem' := by
    rintro a ⟨j, hj⟩
    exact ⟨j, by rw [mul_neg]; exact (adjoinRing T EE).neg_mem hj⟩
  mul_mem' := by
    rintro a b ⟨j, hj⟩ ⟨j', hj'⟩
    refine ⟨j + j', ?_⟩
    have : (p : Ω) ^ (j + j') * (a * b) = ((p : Ω) ^ j * a) * ((p : Ω) ^ j' * b) := by rw [pow_add]; ring
    rw [this]
    exact (adjoinRing T EE).mul_mem hj hj'
  inv_mem' := by
    rintro y ⟨j, hj⟩
    have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
    have hpos : 0 < w (p : Ω) := pos_iff_ne_zero.2 hp0
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    have hx0 : (p : Ω) ^ j * y ≠ 0 := mul_ne_zero (pow_ne_zero _ hpΩ) hy
    have hex : ∃ i : ℕ, w (p : Ω) ^ (i + 1) < w ((p : Ω) ^ j * y) := by
      obtain ⟨i, hi⟩ := _root_.exists_pow_lt_of_lt_one (pos_iff_ne_zero.2 ((Valuation.ne_zero_iff w).2 hx0)) hp1
      exact ⟨i, lt_of_le_of_lt (pow_le_pow_of_le_one zero_le hp1.le (Nat.le_succ i)) hi⟩
    classical
    let i := Nat.find hex
    have hi1 : w (p : Ω) ^ (i + 1) < w ((p : Ω) ^ j * y) := Nat.find_spec hex
    have hi2 : w ((p : Ω) ^ j * y) ≤ w (p : Ω) ^ i := by
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · rw [h0, pow_zero]; exact closure_le_one hj
      · have := Nat.find_min hex (m := i - 1) (by omega)
        rw [not_lt, Nat.sub_add_cancel h0] at this
        exact this
    have hxA := valuationRing_div_uniformizer_pow T hp1 hp0 hroot hpb hsh hj i hi2
    have hxw : w (p : Ω) < w ((p : Ω) ^ j * y / (p : Ω) ^ i) := by
      rw [map_div₀, map_pow (w) (p : Ω) i, lt_div_iff₀ (pow_pos hpos i), ← pow_succ']
      exact hi1
    have h3 := valuationRing_inv_mem T hp1 hp0 hroot hpb hsh hxA hxw
    refine ⟨i + 1, ?_⟩
    have : (p : Ω) ^ (i + 1) * y⁻¹ = (p : Ω) ^ j * ((p : Ω) * ((p : Ω) ^ j * y / (p : Ω) ^ i)⁻¹) := by
      field_simp
      rw [pow_succ']
    rw [this]
    exact (adjoinRing T EE).mul_mem ((adjoinRing T EE).pow_mem (natCast_mem _ p) _) h3

theorem exists_isValueIndependent_isResidueAlgIndependent (T : IsTilt p w wb sh) (hp1 : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {EE : Subfield Ωb}
    (hroot : ∀ N, ∀ z ∈ EE, root p N z ∈ EE) {pb : Ωb} (hpb : pb ∈ EE) (hsh : sh pb = (p : Ω)) :
    ∃ B : Subfield Ω, (∀ z ∈ EE, sh z ∈ B) ∧
      ∀ a ∈ B, w a ≤ 1 → ∃ z ∈ EE, wb z ≤ 1 ∧ w (a - sh z) ≤ w (p : Ω) := by
  have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
  have hint : ∀ z ∈ EE, wb z ≤ 1 → sh z ∈ extensionRing T hp1 hp0 hroot hpb hsh := fun z hz h1 =>
    ⟨0, by
      have h2 : sh z ∈ adjoinRing T EE := le_closure (shift_mem_closedUnitBall hz h1)
      rwa [pow_zero, one_mul]⟩
  refine ⟨extensionRing T hp1 hp0 hroot hpb hsh, fun z hz => ?_, fun a ha ha1 => ?_⟩
  · rcases le_total (wb z) 1 with h1 | h1
    · exact hint z hz h1
    · have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at h1; exact absurd h1 (by simp)
      have h2 : sh z = (sh z⁻¹)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
      rw [h2]
      exact (extensionRing T hp1 hp0 hroot hpb hsh).inv_mem (hint _ (EE.inv_mem hz) (by
        rw [map_inv₀]; exact inv_le_one_of_one_le₀ h1))
  · obtain ⟨j, hj⟩ := ha
    have h1 := valuationRing_div_uniformizer_pow T hp1 hp0 hroot hpb hsh hj j (by
      rw [map_mul, map_pow]; exact mul_le_of_le_one_right zero_le ha1)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero _ hpΩ)] at h1
    obtain ⟨z, hz, hz1, x₁, hx₁, rfl⟩ := valuationRing_decomp T hp1 hp0 hroot hpb hsh h1
    refine ⟨z, hz, hz1, ?_⟩
    rw [add_sub_cancel_left, map_mul]
    exact mul_le_of_le_one_right zero_le (closure_le_one hx₁)

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
