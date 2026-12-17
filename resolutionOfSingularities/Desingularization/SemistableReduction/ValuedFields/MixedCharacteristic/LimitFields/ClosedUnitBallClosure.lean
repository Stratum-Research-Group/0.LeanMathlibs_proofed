import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.TiltCharacterization
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
open Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0} {Ωb : Type u} [Field Ωb] [CharP Ωb p]
  [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

def baseRing (wb : Valuation Ωb ℝ≥0) (sh : Ωb →* Ω) (EE : Subfield Ωb) : Subring Ω :=
  Subring.closure {x | ∃ z ∈ EE, wb z ≤ 1 ∧ sh z = x}

theorem shift_mem_closedUnitBall {EE : Subfield Ωb} {z : Ωb} (hz : z ∈ EE) (h1 : wb z ≤ 1) : sh z ∈ baseRing wb sh EE :=
  Subring.subset_closure ⟨z, hz, h1, rfl⟩

theorem norm_le_one_of_mem_closedUnitBall (T : IsTilt p w wb sh) {EE : Subfield Ωb} {y : Ω} (hy : y ∈ baseRing wb sh EE) : w y ≤ 1 := by
  induction hy using Subring.closure_induction with
  | mem x hx => obtain ⟨z, -, h1, rfl⟩ := hx; exact T.sharp_le_one h1
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact (w.map_add _ _).trans (max_le hx hy)
  | neg x _ hx => rwa [Valuation.map_neg]
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

def closure (w : Valuation Ω ℝ≥0) (R : Subring Ω) (hR : ∀ y ∈ R, w y ≤ 1) : Subring Ω where
  carrier := {x | ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ R, w (x - y) < ε}
  zero_mem' := fun ε hε => ⟨0, R.zero_mem, by simpa using hε⟩
  one_mem' := fun ε hε => ⟨1, R.one_mem, by simpa using hε⟩
  add_mem' := by
    intro a b ha hb ε hε
    obtain ⟨y, hy, h1⟩ := ha ε hε
    obtain ⟨y', hy', h2⟩ := hb ε hε
    refine ⟨y + y', R.add_mem hy hy', ?_⟩
    have : a + b - (y + y') = (a - y) + (b - y') := by ring
    rw [this]
    exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)
  neg_mem' := by
    intro a ha ε hε
    obtain ⟨y, hy, h1⟩ := ha ε hε
    refine ⟨-y, R.neg_mem hy, ?_⟩
    have : -a - -y = -(a - y) := by ring
    rwa [this, Valuation.map_neg]
  mul_mem' := by
    intro a b ha hb ε hε
    obtain ⟨y, hy, h1⟩ := ha (min ε 1) (lt_min hε one_pos)
    obtain ⟨y', hy', h2⟩ := hb ε hε
    refine ⟨y * y', R.mul_mem hy hy', ?_⟩
    have ha1 : w a ≤ 1 := by
      have : a = (a - y) + y := by ring
      rw [this]
      exact (w.map_add _ _).trans (max_le (h1.le.trans (min_le_right _ _)) (hR y hy))
    have : a * b - y * y' = a * (b - y') + (a - y) * y' := by ring
    rw [this]
    refine lt_of_le_of_lt (w.map_add _ _) (max_lt ?_ ?_)
    · rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ha1) h2
    · rw [map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hR y' hy')) (lt_of_lt_of_le h1 (min_le_left _ _))

theorem le_closure {R : Subring Ω} {hR : ∀ y ∈ R, w y ≤ 1} : R ≤ closure w R hR :=
  fun x hx ε hε => ⟨x, hx, by simpa using hε⟩

theorem closure_le_one {R : Subring Ω} {hR : ∀ y ∈ R, w y ≤ 1} {x : Ω} (hx : x ∈ closure w R hR) : w x ≤ 1 := by
  obtain ⟨y, hy, h1⟩ := hx 1 one_pos
  have : x = (x - y) + y := by ring
  rw [this]
  exact (w.map_add _ _).trans (max_le h1.le (hR y hy))

theorem closure_isClosed {R : Subring Ω} {hR : ∀ y ∈ R, w y ≤ 1} {x : Ω}
    (hx : ∀ ε : ℝ≥0, 0 < ε → ∃ y ∈ closure w R hR, w (x - y) < ε) : x ∈ closure w R hR := by
  intro ε hε
  obtain ⟨y, hy, h1⟩ := hx ε hε
  obtain ⟨y', hy', h2⟩ := hy ε hε
  refine ⟨y', hy', ?_⟩
  have : x - y' = (x - y) + (y - y') := by ring
  rw [this]
  exact lt_of_le_of_lt (w.map_add _ _) (max_lt h1 h2)

def adjoinRing (T : IsTilt p w wb sh) (EE : Subfield Ωb) : Subring Ω := closure w (baseRing wb sh EE) fun _ hy => norm_le_one_of_mem_closedUnitBall T hy

section
variable (T : IsTilt p w wb sh) (hp1 : w (p : Ω) < 1) (hp0 : w (p : Ω) ≠ 0) {EE : Subfield Ωb}
  (hroot : ∀ N, ∀ z ∈ EE, root p N z ∈ EE)
include hp1 hp0 hroot

theorem exists_pow_lt_of_lt_one {ε : ℝ≥0} (hε : 0 < ε) : ∃ M : ℕ, w (p : Ω) ^ M < ε := _root_.exists_pow_lt_of_lt_one hε hp1

theorem add_mem_maximalIdeal {a b : Ωb} (ha : a ∈ EE) (hb : b ∈ EE) (ha1 : wb a ≤ 1) (hb1 : wb b ≤ 1) :
    ∃ x ∈ adjoinRing T EE, sh (a + b) = sh a + sh b + (p : Ω) * x := by
  have hpΩ : (p : Ω) ≠ 0 := fun h => hp0 (by rw [h, map_zero])
  refine ⟨(sh (a + b) - sh a - sh b) / (p : Ω), fun ε hε => ?_, by field_simp; ring⟩
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (w := w) hp1 hp0 hroot hε
  let α : baseRing wb sh EE := ⟨sh (root p M a), shift_mem_closedUnitBall (hroot M a ha) (tiltValuation_pthRoot_le_one p wb M ha1)⟩
  let β : baseRing wb sh EE := ⟨sh (root p M b), shift_mem_closedUnitBall (hroot M b hb) (tiltValuation_pthRoot_le_one p wb M hb1)⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) α β M
  have hr' := congrArg (fun z : baseRing wb sh EE => (z : Ω)) hr
  simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast] at hr'
  have e1 : ((α : baseRing wb sh EE) : Ω) = sh (root p M a) := rfl
  have e2 : ((β : baseRing wb sh EE) : Ω) = sh (root p M b) := rfl
  rw [e1, e2, sharp_pthRoot_pow, sharp_pthRoot_pow] at hr'
  refine ⟨((α * β * r : baseRing wb sh EE) : Ω), (α * β * r).2, ?_⟩
  have h1 : (sh (a + b) - sh a - sh b) / (p : Ω) - ((α * β * r : baseRing wb sh EE) : Ω) =
      (sh (a + b) - (sh (root p M a) + sh (root p M b)) ^ p ^ M) / (p : Ω) := by
    rw [hr']
    simp only [Subring.coe_mul, e1, e2]
    field_simp
    ring
  rw [h1, map_div₀]
  refine lt_of_le_of_lt ?_ hM
  rw [div_le_iff₀ (pos_iff_ne_zero.2 hp0), ← pow_succ]
  exact T.sharp_add_approx ha1 hb1 M

theorem closedUnitBall_eq_add {y : Ω} (hy : y ∈ baseRing wb sh EE) :
    ∃ z ∈ EE, wb z ≤ 1 ∧ ∃ x ∈ adjoinRing T EE, y = sh z + (p : Ω) * x := by
  have hsh : ∀ {z : Ωb}, z ∈ EE → wb z ≤ 1 → sh z ∈ adjoinRing T EE := fun hz h1 => le_closure (shift_mem_closedUnitBall hz h1)
  have hpA : (p : Ω) ∈ adjoinRing T EE := natCast_mem _ p
  induction hy using Subring.closure_induction with
  | mem x hx => obtain ⟨z, hz, h1, rfl⟩ := hx; exact ⟨z, hz, h1, 0, (adjoinRing T EE).zero_mem, by simp⟩
  | zero => exact ⟨0, EE.zero_mem, by simp, 0, (adjoinRing T EE).zero_mem, by simp [T.sharp_zero]⟩
  | one => exact ⟨1, EE.one_mem, by simp, 0, (adjoinRing T EE).zero_mem, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨z, hz, h1, x₁, hx₁, rfl⟩ := hx
    obtain ⟨z', hz', h1', x₁', hx₁', rfl⟩ := hy
    obtain ⟨x₂, hx₂, h2⟩ := add_mem_maximalIdeal T hp1 hp0 hroot hz hz' h1 h1'
    refine ⟨z + z', EE.add_mem hz hz', (wb.map_add _ _).trans (max_le h1 h1'), x₁ + x₁' - x₂,
      (adjoinRing T EE).sub_mem ((adjoinRing T EE).add_mem hx₁ hx₁') hx₂, ?_⟩
    rw [h2]; ring
  | neg x _ hx =>
    obtain ⟨z, hz, h1, x₁, hx₁, rfl⟩ := hx
    obtain ⟨x₂, hx₂, h2⟩ := add_mem_maximalIdeal T hp1 hp0 hroot hz (EE.neg_mem hz) h1 (by rwa [Valuation.map_neg])
    rw [add_neg_cancel, T.sharp_zero] at h2
    refine ⟨-z, EE.neg_mem hz, by rwa [Valuation.map_neg], x₂ - x₁, (adjoinRing T EE).sub_mem hx₂ hx₁, ?_⟩
    linear_combination h2
  | mul x y _ _ hx hy =>
    obtain ⟨z, hz, h1, x₁, hx₁, rfl⟩ := hx
    obtain ⟨z', hz', h1', x₁', hx₁', rfl⟩ := hy
    refine ⟨z * z', EE.mul_mem hz hz', by rw [map_mul]; exact mul_le_one' h1 h1',
      sh z * x₁' + x₁ * sh z' + (p : Ω) * (x₁ * x₁'), ?_, by rw [map_mul]; ring⟩
    exact (adjoinRing T EE).add_mem ((adjoinRing T EE).add_mem ((adjoinRing T EE).mul_mem (hsh hz h1) hx₁')
      ((adjoinRing T EE).mul_mem hx₁ (hsh hz' h1'))) ((adjoinRing T EE).mul_mem hpA ((adjoinRing T EE).mul_mem hx₁ hx₁'))

end

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.DenseSubfieldLimit
