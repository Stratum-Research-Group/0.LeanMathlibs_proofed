import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.LimitFields.ClosedUnitBallClosure
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {Ωb : Type u} [Field Ωb] [CharP Ωb p]
  [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

section
variable (T : IsTilt p w wb sh) (hp1 : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {EE : Subfield Ωb}
  (hroot : ∀ N, ∀ z ∈ EE, root p N z ∈ EE) {pb : Ωb} (hpb : pb ∈ EE) (hsh : sh pb = (p : Ω))
include hp1 hp0 hroot hpb hsh

theorem closedUnitBall_div_uniformizer {y : Ω} (hy : y ∈ baseRing wb sh EE) (hyp : w y ≤ w (p : Ω)) : y / (p : Ω) ∈ adjoinRing T EE := by
  have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
  obtain ⟨z, hz, h1, x₁, hx₁, rfl⟩ := closedUnitBall_eq_add T hp1 hp0 hroot hy
  have hwpb : wb pb = w (p : Ω) := by rw [← T.isom, hsh]
  have hpb0 : pb ≠ 0 := fun h => hp0 (by rw [← hwpb, h, map_zero])
  have h2 : wb z ≤ w (p : Ω) := by
    rw [← T.isom]
    have : sh z = (sh z + (p : Ω) * x₁) - (p : Ω) * x₁ := by ring
    rw [this]
    refine (w.map_sub _ _).trans (max_le hyp ?_)
    rw [map_mul]
    exact mul_le_of_le_one_right zero_le (closure_le_one hx₁)
  have h3 : wb (z / pb) ≤ 1 := by
    rw [map_div₀, hwpb]
    exact div_le_one_of_le₀ h2 zero_le
  have h4 : sh z = (p : Ω) * sh (z / pb) := by
    rw [← hsh, ← map_mul, mul_div_cancel₀ _ hpb0]
  have h5 : (sh z + (p : Ω) * x₁) / (p : Ω) = sh (z / pb) + x₁ := by
    rw [h4]; field_simp
  rw [h5]
  exact (adjoinRing T EE).add_mem (le_closure (shift_mem_closedUnitBall (EE.div_mem hz hpb) h3)) hx₁

theorem valuationRing_div_uniformizer {x : Ω} (hx : x ∈ adjoinRing T EE) (hxp : w x ≤ w (p : Ω)) : x / (p : Ω) ∈ adjoinRing T EE := by
  have hpos : 0 < w (p : Ω) := pos_iff_ne_zero.2 hp0
  refine closure_isClosed fun ε hε => ?_
  obtain ⟨y, hy, h1⟩ := hx (min (ε * w (p : Ω)) (w (p : Ω))) (lt_min (mul_pos hε hpos) hpos)
  have hyp : w y ≤ w (p : Ω) := by
    have : y = x - (x - y) := by ring
    rw [this]
    exact (w.map_sub _ _).trans (max_le hxp (h1.le.trans (min_le_right _ _)))
  refine ⟨y / (p : Ω), closedUnitBall_div_uniformizer T hp1 hp0 hroot hpb hsh hy hyp, ?_⟩
  rw [← sub_div, map_div₀, div_lt_iff₀ hpos]
  exact lt_of_lt_of_le h1 (min_le_left _ _)

theorem valuationRing_decomp {x : Ω} (hx : x ∈ adjoinRing T EE) :
    ∃ z ∈ EE, wb z ≤ 1 ∧ ∃ x₁ ∈ adjoinRing T EE, x = sh z + (p : Ω) * x₁ := by
  have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
  obtain ⟨y, hy, h1⟩ := hx (w (p : Ω)) (pos_iff_ne_zero.2 hp0)
  obtain ⟨z, hz, hz1, x₁, hx₁, rfl⟩ := closedUnitBall_eq_add T hp1 hp0 hroot hy
  have h2 := valuationRing_div_uniformizer T hp1 hp0 hroot hpb hsh ((adjoinRing T EE).sub_mem hx (le_closure hy)) h1.le
  refine ⟨z, hz, hz1, x₁ + (x - (sh z + (p : Ω) * x₁)) / (p : Ω), (adjoinRing T EE).add_mem hx₁ h2, ?_⟩
  field_simp
  ring

theorem valuationRing_div_uniformizer_pow {x : Ω} (hx : x ∈ adjoinRing T EE) (j : ℕ) (hxp : w x ≤ w (p : Ω) ^ j) :
    x / (p : Ω) ^ j ∈ adjoinRing T EE := by
  have hpos : 0 < w (p : Ω) := pos_iff_ne_zero.2 hp0
  induction j generalizing x with
  | zero => simpa using hx
  | succ j ih =>
    have h1 : w x ≤ w (p : Ω) := hxp.trans (pow_le_of_le_one zero_le hp1.le (Nat.succ_ne_zero j))
    have h2 := valuationRing_div_uniformizer T hp1 hp0 hroot hpb hsh hx h1
    have h3 := ih h2 (by
      rw [map_div₀, div_le_iff₀ hpos, ← pow_succ]; exact hxp)
    rwa [div_div, ← pow_succ'] at h3

theorem valuationRing_inv_mem {x : Ω} (hx : x ∈ adjoinRing T EE) (hxp : w (p : Ω) < w x) : (p : Ω) * x⁻¹ ∈ adjoinRing T EE := by
  have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
  have hwpb : wb pb = w (p : Ω) := by rw [← T.isom, hsh]
  obtain ⟨z, hz, hz1, x₁, hx₁, rfl⟩ := valuationRing_decomp T hp1 hp0 hroot hpb hsh hx
  have hpx : w ((p : Ω) * x₁) ≤ w (p : Ω) := by
    rw [map_mul]; exact mul_le_of_le_one_right zero_le (closure_le_one hx₁)
  have hwz : w (p : Ω) < wb z := by
    rw [← T.isom]
    by_contra h
    rw [not_lt] at h
    exact absurd ((w.map_add _ _).trans (max_le h hpx)) (not_le.2 hxp)
  have hz0 : z ≠ 0 := fun h => by rw [h, map_zero] at hwz; exact absurd hwz (by simp)
  have hq : wb (pb / z) < 1 := by
    rw [map_div₀, hwpb]
    exact (div_lt_one (lt_of_le_of_lt zero_le hwz)).2 hwz
  have hqA : sh (pb / z) ∈ adjoinRing T EE := le_closure (shift_mem_closedUnitBall (EE.div_mem hpb hz) hq.le)
  set u : Ω := sh (pb / z) * x₁ with hu
  have huA : u ∈ adjoinRing T EE := (adjoinRing T EE).mul_mem hqA hx₁
  have hu1 : w u < 1 := by
    rw [hu, map_mul, T.isom]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (closure_le_one hx₁)) hq
  have hshz : sh z ≠ 0 := fun h => hz0 (by
    have := T.isom z; rw [h, map_zero] at this; exact (map_eq_zero wb).1 this.symm)
  have hpz : sh z * sh (pb / z) = (p : Ω) := by rw [← map_mul, mul_div_cancel₀ _ hz0, hsh]
  have hfac : sh z + (p : Ω) * x₁ = sh z * (1 + u) := by rw [hu, ← hpz]; ring
  have hw1u : w (1 + u) = 1 := by
    have := Valuation.map_add_eq_of_lt_left w (x := 1) (y := u) (by simpa using hu1)
    rw [this, map_one]
  have h1u : (1 + u) ≠ 0 := fun h => by rw [h, map_zero] at hw1u; exact zero_ne_one hw1u
  have hinv : (1 + u)⁻¹ ∈ adjoinRing T EE := by
    refine closure_isClosed fun ε hε => ?_
    obtain ⟨N, hN⟩ := _root_.exists_pow_lt_of_lt_one hε hu1
    refine ⟨∑ j ∈ Finset.range N, (-u) ^ j,
      (adjoinRing T EE).sum_mem fun j _ => (adjoinRing T EE).pow_mem ((adjoinRing T EE).neg_mem huA) j, ?_⟩
    have hg : (∑ j ∈ Finset.range N, (-u) ^ j) * (1 + u) = 1 - (-u) ^ N := by
      have := mul_neg_geom_sum (-u) N
      rw [mul_comm] at this
      rw [← this]; ring
    have : (1 + u)⁻¹ - ∑ j ∈ Finset.range N, (-u) ^ j = (-u) ^ N * (1 + u)⁻¹ := by
      field_simp
      rw [mul_comm (1 + u), hg]; ring
    rw [this, map_mul, map_inv₀, hw1u, inv_one, mul_one, map_pow, Valuation.map_neg]
    exact hN
  have : (p : Ω) * (sh z + (p : Ω) * x₁)⁻¹ = sh (pb / z) * (1 + u)⁻¹ := by
    rw [hfac, ← hpz]
    field_simp
  rw [this]
  exact (adjoinRing T EE).mul_mem hqA hinv

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
