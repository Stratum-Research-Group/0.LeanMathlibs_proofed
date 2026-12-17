import Desingularization.SemistableReduction.ValuedFields.MixedCharacteristic.TiltSubring.TiltCharacterization
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure

open Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions Desingularization.SemistableReduction.RegularModels.LocalUniformization Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.HenselizationClosure Desingularization.SemistableReduction.RegularModels.ValuedFieldExtensions.SeparableTowerInduction

variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {Ωb : Type u} [Field Ωb] [CharP Ωb p] [PerfectRing Ωb p] {wb : Valuation Ωb ℝ≥0} {sh : Ωb →* Ω}

def MemTiltSubring (p : ℕ) [Fact p.Prime] [CharP Ωb p] [PerfectRing Ωb p] (w : Valuation Ω ℝ≥0) (sh : Ωb →* Ω)
    (F : IntermediateField k Ω) (z : Ωb) : Prop :=
  ∀ N, MemAlgebraicClosure w F (sh (root p N z))

variable {F : IntermediateField k Ω}

theorem MemTiltSubring.pthRoot {z : Ωb} (h : MemTiltSubring p w sh F z) (M : ℕ) : MemTiltSubring p w sh F (root p M z) := fun N => by
  rw [pthRoot_pthRoot]; exact h _

theorem MemTiltSubring.sharp {z : Ωb} (h : MemTiltSubring p w sh F z) : MemAlgebraicClosure w F (sh z) := by
  have := h 0
  rwa [pthRoot_zero] at this

theorem MemTiltSubring.one : MemTiltSubring p w sh F (1 : Ωb) := fun N => by
  rw [map_one, map_one]; exact mem_closure_of_mem F.one_mem

theorem MemTiltSubring.zero (T : IsTilt p w wb sh) : MemTiltSubring p w sh F (0 : Ωb) := fun N => by
  rw [map_zero, T.sharp_zero]; exact mem_closure_of_mem F.zero_mem

theorem MemTiltSubring.mul {x y : Ωb} (hx : MemTiltSubring p w sh F x) (hy : MemTiltSubring p w sh F y) : MemTiltSubring p w sh F (x * y) := fun N => by
  rw [map_mul, map_mul]; exact mem_closure_mul (hx N) (hy N)

theorem MemTiltSubring.inv {x : Ωb} (hx : MemTiltSubring p w sh F x) : MemTiltSubring p w sh F x⁻¹ := fun N => by
  rw [map_inv₀]
  by_cases h0 : Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure.root p N x = 0
  · have := hx N
    rw [h0] at this
    rwa [h0, inv_zero]
  · have h1 : sh (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure.root p N x)⁻¹ = (sh (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure.root p N x))⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [← map_mul, inv_mul_cancel₀ h0, map_one]
    rw [h1]; exact mem_closure_inv (hx N)

theorem MemTiltSubring.neg_one : MemTiltSubring p w sh F (-1 : Ωb) := fun N => by
  rw [map_neg, map_one]
  have h : sh (-1) * sh (-1) = 1 := by rw [← map_mul]; simp
  rcases mul_self_eq_one_iff.1 h with h | h
  · rw [h]; exact mem_closure_of_mem F.one_mem
  · rw [h]; exact mem_closure_of_mem (F.neg_mem F.one_mem)

theorem MemTiltSubring.neg {x : Ωb} (hx : MemTiltSubring p w sh F x) : MemTiltSubring p w sh F (-x) := by
  rw [← neg_one_mul]; exact MemTiltSubring.neg_one.mul hx

theorem MemTiltSubring.add_of_approx (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) {x y : Ωb} (hx : MemTiltSubring p w sh F x)
    (hy : MemTiltSubring p w sh F y) (hx1 : wb x ≤ 1) (hy1 : wb y ≤ 1) : MemAlgebraicClosure w F (sh (x + y)) := by
  refine mem_closure_trans (L := closureField w F) (fun b hb => hb) fun ε hε => ?_
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hε hp
  refine ⟨(sh (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure.root p M x) + sh (Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure.root p M y)) ^ p ^ M,
    pow_mem (add_mem (hx M) (hy M)) _, ?_⟩
  refine lt_of_le_of_lt (T.sharp_add_approx hx1 hy1 M) (lt_of_le_of_lt ?_ hM)
  exact pow_le_pow_of_le_one zero_le hp.le (Nat.le_succ M)

theorem MemTiltSubring.add_intCast (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) {x y : Ωb} (hx : MemTiltSubring p w sh F x)
    (hy : MemTiltSubring p w sh F y) (hx1 : wb x ≤ 1) (hy1 : wb y ≤ 1) : MemTiltSubring p w sh F (x + y) := fun N => by
  rw [map_add]
  exact MemTiltSubring.add_of_approx T hp (hx.pthRoot N) (hy.pthRoot N) (tiltValuation_pthRoot_le_one p wb N hx1) (tiltValuation_pthRoot_le_one p wb N hy1)

theorem MemTiltSubring.add_of_le (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) {x y : Ωb} (hx : MemTiltSubring p w sh F x)
    (hy : MemTiltSubring p w sh F y) (h : wb y ≤ wb x) : MemTiltSubring p w sh F (x + y) := by
  by_cases h0 : x = 0
  · rw [h0, zero_add]; exact hy
  · have e : x + y = x * (1 + y * x⁻¹) := by field_simp
    rw [e]
    refine hx.mul (MemTiltSubring.add_intCast T hp MemTiltSubring.one (hy.mul hx.inv) (by rw [map_one]) ?_)
    rw [map_mul, map_inv₀]
    exact mul_inv_le_one_of_le₀ h zero_le

theorem MemTiltSubring.add (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) {x y : Ωb} (hx : MemTiltSubring p w sh F x)
    (hy : MemTiltSubring p w sh F y) : MemTiltSubring p w sh F (x + y) := by
  rcases le_total (wb y) (wb x) with h | h
  · exact MemTiltSubring.add_of_le T hp hx hy h
  · rw [add_comm]; exact MemTiltSubring.add_of_le T hp hy hx h

def tiltSubring (T : IsTilt p w wb sh) (hp : w (p : Ω) < 1) (F : IntermediateField k Ω) : Subfield Ωb where
  carrier := {z | MemTiltSubring p w sh F z}
  mul_mem' hx hy := MemTiltSubring.mul hx hy
  one_mem' := MemTiltSubring.one
  add_mem' hx hy := MemTiltSubring.add T hp hx hy
  zero_mem' := MemTiltSubring.zero T
  neg_mem' hx := MemTiltSubring.neg hx
  inv_mem' _ hx := MemTiltSubring.inv hx

end Desingularization.SemistableReduction.RegularModels.MixedCharacteristic.TiltOfAlgebraicClosure
