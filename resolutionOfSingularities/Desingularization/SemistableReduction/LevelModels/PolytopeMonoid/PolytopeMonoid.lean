import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolytopeMonoidSaturation.PolytopeMonoidGeneration

open scoped BigOperators

universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization

variable {k : Type u} [Field k] {vk : Valuation k NNReal} {r m : ℕ}

namespace PolytopeMonoid

theorem mul_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {q q' : k × (Fin r → ℤ)} (hq : q ∈ polytopeMonoid vk t) (hq' : q' ∈ polytopeMonoid vk t) :
    ((q.1 * q'.1, q.2 + q'.2) : k × (Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s
  have h : q.1 * q'.1 * ((∏ i, t s i ^ (q.2 + q'.2) i : kˣ) : k) =
      (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) * (q'.1 * ((∏ i, t s i ^ q'.2 i : kˣ) : k)) := by
    simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]; ring
  dsimp only
  rw [h, map_mul]; exact mul_le_one' (hq s) (hq' s)

theorem zero_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} (a : Fin r → ℤ) : ((0 : k), a) ∈ polytopeMonoid vk t := by
  intro s; simp

theorem const_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} {c : k} (hc : vk c ≤ 1) : (c, (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := by
  intro s; simpa using hc

theorem one_mem_polytopeMonoid {t : Fin m → Fin r → kˣ} : ((1 : k), (0 : Fin r → ℤ)) ∈ polytopeMonoid vk t := const_mem_polytopeMonoid (by simp)

end PolytopeMonoid

theorem exists_pow_mul_mem_polytopeMonoid (t : Fin m → Fin r → kˣ) {ϖ : k} (h1 : vk ϖ < 1) (q : k × (Fin r → ℤ)) :
    ∃ M : ℕ, (ϖ ^ M * q.1, q.2) ∈ polytopeMonoid vk t := by
  set B : NNReal := ∑ s, vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))
  have hB : 0 < B + 1 := add_pos_of_nonneg_of_pos zero_le zero_lt_one
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (inv_pos.2 hB) h1
  refine ⟨M, fun s => ?_⟩
  have hs : vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ B :=
    Finset.single_le_sum (f := fun s => vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k))) (fun _ _ => zero_le) (Finset.mem_univ s)
  dsimp only
  rw [mul_assoc, map_mul, map_pow]
  calc vk ϖ ^ M * vk (q.1 * ((∏ i, t s i ^ q.2 i : kˣ) : k)) ≤ (B + 1)⁻¹ * (B + 1) :=
        mul_le_mul' hM.le (hs.trans (le_add_of_nonneg_right zero_le_one))
    _ = 1 := inv_mul_cancel₀ hB.ne'

theorem exists_const_mul_mem_polytopeMonoid [DiscretelyValuedBaseSubfield vk] (t : Fin m → Fin r → kˣ) (q : k × (Fin r → ℤ)) :
    ∃ c : k, c ≠ 0 ∧ vk c ≤ 1 ∧ (c * q.1, q.2) ∈ polytopeMonoid vk t := by
  obtain ⟨M, hM⟩ := exists_pow_mul_mem_polytopeMonoid t (DiscretelyValuedBaseSubfield.lt (vk := vk)) q
  exact ⟨DiscretelyValuedBaseSubfield.ϖ₀ vk ^ M, pow_ne_zero _ (DiscretelyValuedBaseSubfield.ne (vk := vk)),
    by rw [map_pow]; exact pow_le_one₀ zero_le (DiscretelyValuedBaseSubfield.lt (vk := vk)).le, hM⟩

end Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids
