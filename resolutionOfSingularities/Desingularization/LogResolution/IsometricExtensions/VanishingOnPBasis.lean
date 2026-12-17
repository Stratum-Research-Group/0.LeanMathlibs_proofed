import Desingularization.LogResolution.UniformizationStates.PolynomialActions
universe u
namespace Desingularization.LogResolution.FiberSystems.PBasisVanishing

theorem eq_zero_of_eq_zero_on_isPBasis {L P : Type u} [Field L] [Field P] (p : ℕ) [Fact p.Prime] [CharP L p] (η : L →+* P)
    (Δ : L → P) (hadd : ∀ x y, Δ (x + y) = Δ x + Δ y) (hmul : ∀ x y, Δ (x * y) = η x * Δ y + η y * Δ x)
    {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → L) (hy : Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis y) (h0 : ∀ i, Δ (y i) = 0)
    (x : L) : Δ x = 0 := by
  classical
  have hP : CharP P p := charP_of_injective_ringHom η.injective p
  have hq : ringExpChar L = p := ringExpChar.eq L p
  have hz : Δ 0 = 0 := by
    have := hadd 0 0
    rw [add_zero] at this
    linear_combination -this
  have h1 : Δ 1 = 0 := by
    have := hmul 1 1
    rw [mul_one, map_one, one_mul] at this
    linear_combination -this
  have hpow : ∀ (a : L) (n : ℕ), Δ (a ^ n) = (n : P) * η a ^ (n - 1) * Δ a := by
    intro a n
    induction n with
    | zero => simp [h1]
    | succ n ih =>
      rw [pow_succ, hmul, ih, map_pow]
      rcases n with _ | n
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [pow_succ]
        ring
  have hpowz : ∀ (a : L) (n : ℕ), Δ a = 0 → Δ (a ^ n) = 0 := fun a n ha => by rw [hpow, ha, mul_zero]
  have hfrob : ∀ a : L, Δ (a ^ ringExpChar L) = 0 := fun a => by
    rw [hq, hpow, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ z ∈ s, Δ (f z) = 0) → Δ (∑ z ∈ s, f z) = 0 := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | insert z s hzs ih =>
      rw [Finset.sum_insert hzs, hadd, hf z (Finset.mem_insert_self z s),
        ih fun w hw => hf w (Finset.mem_insert_of_mem hw), add_zero]
  have hprod : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ z ∈ s, Δ (f z) = 0) → Δ (∏ z ∈ s, f z) = 0 := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using h1
    | insert z s hzs ih =>
      rw [Finset.prod_insert hzs, hmul, hf z (Finset.mem_insert_self z s),
        ih fun w hw => hf w (Finset.mem_insert_of_mem hw), mul_zero, mul_zero, add_zero]
  obtain ⟨a, ha, -⟩ := hy x
  rw [ha]
  refine hsum _ _ fun I _ => ?_
  rw [hmul, hfrob, hprod _ _ fun i _ => hpowz _ _ (h0 i), mul_zero, mul_zero, add_zero]

end Desingularization.LogResolution.FiberSystems.PBasisVanishing
